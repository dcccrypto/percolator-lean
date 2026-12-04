/-
  Percolator.Verify.UserPromises
  **Headline User Promises (P1, P3, P4, P5, P12) on Compiled `Percolator.Program` & `PercolatorBoundedTrace`**:

  Closes the real user-promise gaps directly against compiled `Percolator.Program` handlers and lifts
  them over `InsReceiptSum.PercolatorBoundedTrace` (**ZERO `hPosShares`, ZERO `hMatcherLaw`, ZERO `hNoDup`**):

  - **P1 — Rug Isolation (`p1_settleFirewallLoss_leg_firewall`, `p1_settleAndRefreshLeg_leg_firewall`,
    `p1_step_other_market_never_raids_leg_lockedMm`, `p1_other_market_never_raids_leg_lockedMm`)**
  - **P3 — Price Speed Limit & `≥ k` Slots Survival (`p3_compiled_handleUpdateOracle_speed_limit`,
    `p3_compiled_oracle_clamp_and_survival_slots`)**
  - **P4 — Trace-Level ADL Bound (`p4_step_adl_only_on_own_market_mode0_liquidation`,
    `p4_adl_only_on_own_market_bankruptcy_and_prorata`)**
  - **P5 — Immutable Fee Rate (`p5_compiled_tradeFee_compute_and_credit`,
    `p5_compiled_creditTradeFee_uses_immutable_rate`)**
  - **P12 — True Bounded Active-User Event Ledger (`p12_bounded_active_user_step`,
    `p12_bounded_active_user_trace`, `p12_nonsigning_bounded_active_user_trace`)**

  STRICTLY PURE KERNEL LEAN 4:
  - ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `bv_decide`,
  - ZERO `maxHeartbeats` / `maxRecDepth` bumps, ZERO warnings,
  - Strictly `[propext, Classical.choice, Quot.sound]`,
  - ZERO unconstrained existential variables (`Hygiene.auditNamespace` clean).
-/
import Percolator.Verify.InsReceiptSum
import Percolator.Verify.U4U6Compiled
import Percolator.Verify.Z1BirthParams
import Percolator.Verify.UserLedger
import Percolator.Verify.T7BlackoutAndT8AmmEdge
import Percolator.Verify.T10Rounding

namespace Percolator.Verify.UserPromises

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainCommit Percolator.Verify.ChainLift
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames
open Percolator.Verify.ChainOp12Swap Percolator.Verify.ChainBridge
open Percolator.Verify.InsReceiptSum Percolator.Verify.U4U6Compiled
open Percolator.Verify.Z1BirthParams Percolator.Verify.UserLedger

/-! ===========================================================================
    SECTION 0: SHARED CHAIN ACCESSORS & COMPACT MEMORY/LEG HELPERS
    =========================================================================== -/

def legByteOff (idx : Nat) : Nat := PflOff.headerSize.toNat + idx * PflOff.legStride.toNat
def chainPflLegLockedMm (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + LegOff.lockedMm.toNat)).toNat
def chainPflLegRawPosPnl (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + LegOff.posPnl.toNat)).toNat
def chainPflLegRawBasis (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + LegOff.rawBasis.toNat)).toNat
def chainPflLegSide (c : Chain) (pKey : Pubkey) (idx : Nat) : UInt8 :=
  byteArrayRead (c.acctOrEmpty pKey).data (legByteOff idx + LegOff.side.toNat)
def chainPflLegEntryK (c : Chain) (pKey : Pubkey) (idx : Nat) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + LegOff.entryK.toNat)).toNat
def chainMktRealizedPool (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.realizedPool.toNat).toNat
def chainMktAdlLong (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.adlLong.toNat).toNat
def chainMktAdlShort (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.adlShort.toNat).toNat
def chainMktOiLong (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.oiLong.toNat).toNat
def chainMktOiShort (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.oiShort.toNat).toNat
def chainMktRawBasisLong (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.rawBasisLong.toNat).toNat
def chainMktRawBasisShort (c : Chain) (mKey : Pubkey) : Nat :=
  (byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.rawBasisShort.toNat).toNat
def chainMktTradeFeeBps (c : Chain) (mKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.tradeFeeBps.toNat
def chainMktRewardBps (c : Chain) (mKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.rewardBps.toNat
def chainMktFundingCfg (c : Chain) (mKey : Pubkey) : UInt64 :=
  byteArrayReadU64 (c.acctOrEmpty mKey).data MktOff.fundingCfg.toNat

/-- Market `mKey` is initialized and has experienced ZERO ADL (`oi = rawBasis ∧ adl = ADL_ONE` on both sides). -/
def MktNoAdl (df : DeploymentFacts) (mKey : Pubkey) (c : Chain) : Prop :=
  ∃ mA : ChainAcct,
    c.accts mKey = some mA ∧ ChainIsInitMarket df.percProgId mA ∧
    byteArrayReadU64 mA.data MktOff.oiLong.toNat = byteArrayReadU64 mA.data MktOff.rawBasisLong.toNat ∧
    byteArrayReadU64 mA.data MktOff.oiShort.toNat = byteArrayReadU64 mA.data MktOff.rawBasisShort.toNat ∧
    byteArrayReadU64 mA.data MktOff.adlLong.toNat = ADL_ONE ∧
    byteArrayReadU64 mA.data MktOff.adlShort.toNat = ADL_ONE

/-- All 104 bytes of leg slot `idx` in `pKey` are identical between `c` and `c'`. -/
def ChainLegBitIdentical (c c' : Chain) (pKey : Pubkey) (idx : Nat) : Prop :=
  ∀ off : Nat, off < PflOff.legStride.toNat →
    byteArrayRead (c'.acctOrEmpty pKey).data (legByteOff idx + off) =
      byteArrayRead (c.acctOrEmpty pKey).data (legByteOff idx + off)

theorem u64_add_nw {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_sub_nw {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem legPtrAt_toNat {pData slotIdx : UInt64}
    (hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : slotIdx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt pData slotIdx).toNat = pData.toNat + legByteOff slotIdx.toNat := by
  unfold Program.legPtrAt legByteOff
  have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hZ : PflOff.size.toNat = 976 := rfl; have hM : MAX_LEGS.toNat = 8 := rfl
  have hMul : (slotIdx * PflOff.legStride).toNat = slotIdx.toNat * 104 := by
    rw [UInt64.toNat_mul, hS, Nat.mod_eq_of_lt (by omega)]
  have hAdd1 : (pData + PflOff.headerSize).toNat = pData.toNat + 144 := u64_add_nw (by omega)
  rw [u64_add_nw (by rw [hAdd1, hMul]; omega), hAdd1, hMul, hH, hS, Nat.add_assoc]

private theorem legPtrAt_nw {pData slotIdx : UInt64}
    (hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64) (hIdx : slotIdx.toNat < MAX_LEGS.toNat) :
    (Program.legPtrAt pData slotIdx).toNat + PflOff.legStride.toNat < 2 ^ 64 := by
  rw [legPtrAt_toNat hPNW hIdx]; unfold legByteOff
  have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  have hZ : PflOff.size.toNat = 976 := rfl; have hM : MAX_LEGS.toNat = 8 := rfl
  rw [hS, hH] at *; omega

private theorem leg_inSpan_disjoint {pData s1 s2 : UInt64}
    (hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64)
    (h1 : s1.toNat < MAX_LEGS.toNat) (h2 : s2.toNat < MAX_LEGS.toNat) (hne : s1 ≠ s2) :
    ∀ x : UInt64, inSpanNat (Program.legPtrAt pData s1) PflOff.legStride.toNat x →
      ¬ inSpanNat (Program.legPtrAt pData s2) PflOff.legStride.toNat x := by
  intro x hx1 hx2
  have hN1 := legPtrAt_toNat hPNW h1; have hN2 := legPtrAt_toNat hPNW h2
  have hneN : s1.toNat ≠ s2.toNat := fun he => hne (UInt64.toNat_inj.mp he)
  unfold inSpanNat at hx1 hx2; rw [hN1] at hx1; rw [hN2] at hx2
  unfold legByteOff at hx1 hx2
  have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl
  rw [hS, hH] at hx1 hx2; omega

private theorem leg_disjoint_from_hdr {pData sB : UInt64}
    (hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64) (hB : sB.toNat < MAX_LEGS.toNat) :
    ∀ x : UInt64, inSpanNat (Program.legPtrAt pData sB) PflOff.legStride.toNat x →
      ¬ inSpanNat pData PflOff.headerSize.toNat x := by
  intro x hx1 hx2
  have hNB := legPtrAt_toNat hPNW hB
  unfold inSpanNat at hx1 hx2; rw [hNB] at hx1; unfold legByteOff at hx1
  have hH : PflOff.headerSize.toNat = 144 := rfl; rw [hH] at hx1 hx2; omega

private theorem readU64_eq_of_span {s1 s2 : SvmState} {base off : UInt64} {sz : Nat}
    (hNW : base.toNat + sz < 2 ^ 64) (hFit : off.toNat + 8 ≤ sz)
    (hEq : ∀ x : UInt64, inSpanNat base sz x → s1.mem x = s2.mem x) :
    s1.readU64 (base + off) = s2.readU64 (base + off) := by
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  exact readU64_eq_of_memEqRange (by rw [hbo]; omega) fun x hx => by
    unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl
    exact hEq x ⟨by rw [hbo] at hx; omega, by rw [hbo] at hx; omega⟩

private theorem readU8_eq_of_span {s1 s2 : SvmState} {base off : UInt64} {sz : Nat}
    (hNW : base.toNat + sz < 2 ^ 64) (hFit : off.toNat < sz)
    (hEq : ∀ x : UInt64, inSpanNat base sz x → s1.mem x = s2.mem x) :
    s1.readU8 (base + off) = s2.readU8 (base + off) := by
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  exact hEq (base + off) ⟨by rw [hbo]; omega, by rw [hbo]; omega⟩

private theorem readU64_eq_of_outside {s1 s2 : SvmState} {p q : UInt64}
    (hpNW : p.toNat + 8 < 2 ^ 64)
    (hDisj : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hOut : ∀ x : UInt64, ¬ inSpanNat q 8 x → s1.mem x = s2.mem x) :
    s1.readU64 p = s2.readU64 p :=
  readU64_eq_of_memEqRange (Nat.le_of_lt hpNW) fun x hx => hOut x fun hq => by
    unfold inSpan at hx; unfold inSpanNat at hq; have : (8 : UInt64).toNat = 8 := rfl
    rcases hDisj with d | d <;> omega

private theorem cfs_storeU64_at {R : UInt64 → Prop} {base off v : Ptr}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpanNat (base + off) 8 x → R x) : CpiFreeSpec R 0 (storeU64 base off v) :=
  cfs_rawStoreU64 (base + off) v hNW (fun x _ hx => hSub x hx)

private theorem cfs_addU64At_at {R : UInt64 → Prop} {base off delta : Ptr}
    (hNW : (base + off).toNat + 8 ≤ 2 ^ 64)
    (hSub : ∀ x, inSpanNat (base + off) 8 x → R x) : CpiFreeSpec R 0 (Program.addU64At base off delta) := by
  unfold Program.addU64At
  exact cfs_bind0 (cfs_loadU64 base off) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_storeU64_at hNW hSub

private theorem byteArrayReadU32_eq_of_range {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 4 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU32 a off = byteArrayReadU32 b off := by
  unfold byteArrayReadU32
  have h0 := h 0 (by decide); simp only [Nat.add_zero] at h0
  rw [h0, h 1 (by decide), h 2 (by decide), h 3 (by decide)]

private theorem byteArrayReadU64_eq_of_range {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 8 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadU64 a off = byteArrayReadU64 b off := by
  unfold byteArrayReadU64
  rw [byteArrayReadU32_eq_of_range (a := a) (b := b) (off := off) (fun k hk => h k (by omega)),
      byteArrayReadU32_eq_of_range (a := a) (b := b) (off := off + 4) (fun k hk => by simpa [Nat.add_assoc] using h (4 + k) (by omega))]

private theorem byteArrayReadPubkey_eq_of_range {a b : ByteArray} {off : Nat}
    (h : ∀ k, k < 32 → byteArrayRead a (off + k) = byteArrayRead b (off + k)) :
    byteArrayReadPubkey a off = byteArrayReadPubkey b off := by
  unfold byteArrayReadPubkey
  rw [byteArrayReadU64_eq_of_range (a := a) (b := b) (off := off) (fun k hk => h k (by omega)),
      byteArrayReadU64_eq_of_range (a := a) (b := b) (off := off + 8) (fun k hk => by simpa [Nat.add_assoc] using h (8 + k) (by omega)),
      byteArrayReadU64_eq_of_range (a := a) (b := b) (off := off + 16) (fun k hk => by simpa [Nat.add_assoc] using h (16 + k) (by omega)),
      byteArrayReadU64_eq_of_range (a := a) (b := b) (off := off + 24) (fun k hk => by simpa [Nat.add_assoc] using h (24 + k) (by omega))]

theorem chainLegBitIdentical_fields {c c' : Chain} {pKey : Pubkey} {idx : Nat}
    (h : ChainLegBitIdentical c c' pKey idx) :
    chainPflLegActive c' pKey idx = chainPflLegActive c pKey idx ∧
    chainPflLegMarket c' pKey idx = chainPflLegMarket c pKey idx ∧
    chainPflLegLockedMm c' pKey idx = chainPflLegLockedMm c pKey idx ∧
    chainPflLegPosPnl c' pKey idx = chainPflLegPosPnl c pKey idx ∧
    chainPflLegRawPosPnl c' pKey idx = chainPflLegRawPosPnl c pKey idx ∧
    chainPflLegRawBasis c' pKey idx = chainPflLegRawBasis c pKey idx ∧
    chainPflLegSide c' pKey idx = chainPflLegSide c pKey idx ∧
    chainPflLegEntryK c' pKey idx = chainPflLegEntryK c pKey idx := by
  have hAct : chainPflLegActive c' pKey idx = chainPflLegActive c pKey idx := by
    unfold chainPflLegActive; change (byteArrayRead _ (legByteOff idx + 0) != 0) = (byteArrayRead _ (legByteOff idx + 0) != 0)
    rw [h 0 (by decide)]
  have hMkt : chainPflLegMarket c' pKey idx = chainPflLegMarket c pKey idx := by
    unfold chainPflLegMarket
    exact byteArrayReadPubkey_eq_of_range fun k hk => by
      simpa [legByteOff, Nat.add_assoc] using h (LegOff.market.toNat + k) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hU64 : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.legStride.toNat →
      byteArrayReadU64 (c'.acctOrEmpty pKey).data (legByteOff idx + off.toNat) =
      byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + off.toNat) := fun off hfit =>
    byteArrayReadU64_eq_of_range fun k hk => by simpa [Nat.add_assoc] using h (off.toNat + k) (by omega)
  have hPnl : chainPflLegPosPnl c' pKey idx = chainPflLegPosPnl c pKey idx := by
    unfold chainPflLegPosPnl; rw [hAct]; have hp := hU64 LegOff.posPnl (by decide); unfold legByteOff at hp; rw [hp]
  exact ⟨hAct, hMkt, by unfold chainPflLegLockedMm; rw [hU64 LegOff.lockedMm (by decide)], hPnl,
    by unfold chainPflLegRawPosPnl; rw [hU64 LegOff.posPnl (by decide)],
    by unfold chainPflLegRawBasis; rw [hU64 LegOff.rawBasis (by decide)],
    h LegOff.side.toNat (by decide),
    by unfold chainPflLegEntryK; rw [hU64 LegOff.entryK (by decide)]⟩

/-! ===========================================================================
    SECTION 1A: P1 — COMPILED RUG ISOLATION ON `settleFirewallLoss` & `settleAndRefreshLeg`
    =========================================================================== -/

private theorem subU64At_mem_outside {base off delta : UInt64} {s s' : SvmState}
    (hNW : base.toNat + off.toNat + 8 < 2 ^ 64)
    (h : Program.subU64At base off delta s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    delta.toNat ≤ (s.readU64 (base + off)).toNat ∧
    (s'.readU64 (base + off)).toNat = (s.readU64 (base + off)).toNat - delta.toNat ∧
    (∀ x : UInt64, ¬ inSpanNat (base + off) 8 x → s'.mem x = s.mem x) := by
  unfold Program.subU64At at h
  obtain ⟨v, sv, hv, kv⟩ := bind_ok_elim h; have ⟨hvEq, _⟩ := UserSecurity.loadU64_ok_pure hv; subst sv
  obtain ⟨nv, snv, hnv, knv⟩ := bind_ok_elim kv
  have ⟨_, hLe, hEqN, _⟩ := UserSecurity.checkedSub64_ok_pure hnv; subst snv
  have hs' := UserSecurity.storeU64_ok_pure knv
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  refine ⟨by rw [hs']; rfl, by rw [← hvEq]; exact hLe, ?_, fun x hN => ?_⟩
  · rw [hs', UserSecurity.readU64_writeU64_same_pure s (base + off) nv, hEqN, hvEq]
  · rw [hs']; exact UserSecurity.mem_writeU64_outside_pure s (base + off) x nv (by rw [hbo]; omega) hN

private theorem addU64At_mem_outside {base off delta : UInt64} {s s' : SvmState}
    (hNW : base.toNat + off.toNat + 8 < 2 ^ 64)
    (h : Program.addU64At base off delta s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    (s'.readU64 (base + off)).toNat = (s.readU64 (base + off)).toNat + delta.toNat ∧
    (∀ x : UInt64, ¬ inSpanNat (base + off) 8 x → s'.mem x = s.mem x) := by
  unfold Program.addU64At at h
  obtain ⟨v, sv, hv, kv⟩ := bind_ok_elim h; have ⟨hvEq, _⟩ := UserSecurity.loadU64_ok_pure hv; subst sv
  obtain ⟨nv, snv, hnv, knv⟩ := bind_ok_elim kv
  have ⟨_, _, hEqN, _⟩ := UserSecurity.checkedAdd64_ok_pure hnv; subst snv
  have hs' := UserSecurity.storeU64_ok_pure knv
  have hbo := u64_add_nw (a := base) (b := off) (by omega)
  refine ⟨by rw [hs']; rfl, ?_, fun x hN => ?_⟩
  · rw [hs', UserSecurity.readU64_writeU64_same_pure s (base + off) nv, hEqN, hvEq]
  · rw [hs']; exact UserSecurity.mem_writeU64_outside_pure s (base + off) x nv (by rw [hbo]; omega) hN

private theorem writeOffShortfall_exact {mData sf outSf : UInt64} {allowB : Bool} {s s' : SvmState}
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (h : Program.writeOffShortfall mData sf allowB s = .ok outSf s') :
    outSf.toNat ≤ sf.toNat ∧ s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ¬ inSpanNat mData MktOff.size.toNat x → s'.mem x = s.mem x) := by
  unfold Program.writeOffShortfall at h
  by_cases h0 : (sf == 0) = true
  · simp only [h0, ↓reduceIte] at h; cases h; exact ⟨Nat.zero_le _, rfl, fun _ _ => rfl⟩
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hab : (!allowB) = true
  · simp only [hab, ↓reduceIte] at h; cases h
  simp only [hab, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨fronted, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  let wo := if sf < fronted then sf else fronted
  have hWoLe : wo.toNat ≤ sf.toNat := by
    show (if sf < fronted then sf else fronted).toNat ≤ sf.toNat
    by_cases hc : sf < fronted <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_refl _
    · have : ¬ sf.toNat < fronted.toNat := fun ht => hc (UInt64.lt_iff_toNat_lt.mpr ht); omega
  have hSubOut : (sf - wo).toNat ≤ sf.toNat := by rw [u64_sub_nw hWoLe]; omega
  have hTail : ∀ (sA : SvmState), sA.stackSp = s.stackSp →
      (∀ x, ¬ inSpanNat mData MktOff.size.toNat x → sA.mem x = s.mem x) →
      (let remSf := sf - wo; if remSf > 0 then do storeU8 mData MktOff.deficitMode 1; pure remSf else pure remSf) sA = .ok outSf s' →
      outSf.toNat ≤ sf.toNat ∧ s'.stackSp = s.stackSp ∧
      (∀ x, ¬ inSpanNat mData MktOff.size.toNat x → s'.mem x = s.mem x) := by
    intro sA hSpA hMA kA
    by_cases hrem : sf - wo > 0
    · simp only [hrem, ↓reduceIte] at kA
      obtain ⟨_, sB, hB, kB⟩ := bind_ok_elim kA; have hsB := UserSecurity.storeU8_ok_pure hB; cases kB
      have hOff := u64_add_nw (a := mData) (b := MktOff.deficitMode) (by have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      refine ⟨hSubOut, by rw [hsB]; exact hSpA, fun x hN => ?_⟩
      rw [hsB]; change (if x == mData + MktOff.deficitMode then 1 else sA.mem x) = s.mem x
      have hne : (x == mData + MktOff.deficitMode) = false := beq_false_of_ne fun he =>
        hN ⟨by rw [he, hOff]; omega, by rw [he, hOff]; have : MktOff.deficitMode.toNat = 5 := rfl; have : MktOff.size.toNat = 416 := rfl; omega⟩
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hMA x hN
    · simp only [hrem, ↓reduceIte] at kA; cases kA; exact ⟨hSubOut, hSpA, hMA⟩
  by_cases hwo : wo > 0
  · simp only [wo, hwo, ↓reduceIte] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1
    have ⟨hSp2, _, _, hM2⟩ := subU64At_mem_outside (by have : MktOff.insFronted.toNat = 232 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) h2
    have hOff := u64_add_nw (a := mData) (b := MktOff.insFronted) (by have : MktOff.insFronted.toNat = 232 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
    exact hTail s2 hSp2 (fun x hN => hM2 x fun hin => hN (by unfold inSpanNat at hin; rw [hOff] at hin; have : MktOff.insFronted.toNat = 232 := rfl; have : MktOff.size.toNat = 416 := rfl; exact ⟨by omega, by omega⟩)) k2
  · simp only [wo, hwo, ↓reduceIte] at k1; exact hTail s rfl (fun _ _ => rfl) k1

private theorem creditMarketFromLoser_mem_outside {dData mData capDeb : UInt64} {s s' : SvmState}
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64)
    (h : Program.creditMarketFromLoser dData mData capDeb s = .ok () s') :
    s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x → s'.mem x = s.mem x) := by
  unfold Program.creditMarketFromLoser at h
  obtain ⟨fronted, s1, h1, k1⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  let repay := if capDeb < fronted then capDeb else fronted
  have hNotOff : ∀ {b off : UInt64} {sz : Nat} {x : UInt64}, b.toNat + sz < 2 ^ 64 → off.toNat + 8 ≤ sz →
      ¬ inSpanNat b sz x → ¬ inSpanNat (b + off) 8 x := fun {b off sz x} hnw hfit hN hin => by
    have hbo := u64_add_nw (a := b) (b := off) (by omega); unfold inSpanNat at hin; rw [hbo] at hin; exact hN ⟨by omega, by omega⟩
  have hTail : ∀ (sA : SvmState), sA.stackSp = s.stackSp →
      (∀ x, ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x → sA.mem x = s.mem x) →
      (let toR := capDeb - repay
       if toR > 0 then do Program.addU64At mData MktOff.realizedPool toR; Program.addU64At dData DexOff.totalResidual toR else pure ()) sA = .ok () s' →
      s'.stackSp = s.stackSp ∧
      (∀ x, ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x → s'.mem x = s.mem x) := by
    intro sA hSpA hMA kA
    by_cases hR : capDeb - repay > 0
    · simp only [hR, ↓reduceIte] at kA
      obtain ⟨_, sB, hB, kB⟩ := bind_ok_elim kA
      have ⟨hSpB, _, hMB⟩ := addU64At_mem_outside (by have : MktOff.realizedPool.toNat = 216 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) hB
      have ⟨hSpC, _, hMC⟩ := addU64At_mem_outside (by have : DexOff.totalResidual.toNat = 184 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) kB
      exact ⟨by rw [hSpC, hSpB, hSpA], fun x hND hNM =>
        (hMC x (hNotOff hDNW (by decide) hND)).trans ((hMB x (hNotOff hMNW (by decide) hNM)).trans (hMA x hND hNM))⟩
    · simp only [hR, ↓reduceIte] at kA; cases kA; exact ⟨hSpA, hMA⟩
  by_cases hRep : repay > 0
  · simp only [repay, hRep, ↓reduceIte] at k1
    obtain ⟨_, s2a, h2a, k2a⟩ := bind_ok_elim k1
    have ⟨hSp2a, _, _, hM2a⟩ := subU64At_mem_outside (by have : MktOff.insFronted.toNat = 232 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) h2a
    obtain ⟨_, s2b, h2b, k2b⟩ := bind_ok_elim k2a
    have ⟨hSp2b, _, hM2b⟩ := addU64At_mem_outside (by have : MktOff.insurance.toNat = 224 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) h2b
    obtain ⟨_, s2c, h2c, k2c⟩ := bind_ok_elim k2b
    have ⟨hSp2c, _, hM2c⟩ := addU64At_mem_outside (by have : DexOff.totalInsurance.toNat = 176 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) h2c
    exact hTail s2c (by rw [hSp2c, hSp2b, hSp2a]) (fun x hND hNM =>
      (hM2c x (hNotOff hDNW (by decide) hND)).trans ((hM2b x (hNotOff hMNW (by decide) hNM)).trans (hM2a x (hNotOff hMNW (by decide) hNM)))) k2c
  · simp only [repay, hRep, ↓reduceIte] at k1; exact hTail s rfl (fun _ _ _ => rfl) k1

/-- **P1 CORE (`p1_settleFirewallLoss_leg_firewall`)**:
    Directly on compiled `Program.settleFirewallLoss`:
    When market `R` (at leg slot `slotR`) incurs a loss `loss`, `settleFirewallLoss`:
    1. Debits ONLY (a) `leg[slotR].posPnl`, (b) free capital `pfl.capital`, and
       (c) `leg[slotR].lockedMm` (ONLY market `R`'s own leg!), with exact loss waterfall
       `pnlBurned + freeDeb + lockDeb + rawSf = loss`, `lockDeb ≤ totalLockedMm`, and zero shielding
       (`rawSf > 0 → freeCap' = 0 ∧ leg[slotR].lockedMm' = 0`),
    2. Leaves EVERY OTHER leg slot `slotB ≠ slotR` (`< 8`) 100% BIT-IDENTICAL across all 104 bytes
       (`lockedMm`, `posPnl`, `rawBasis`, `side`, `entryK`, ...),
    3. Leaves EVERY OTHER market `mBData` (disjoint from `dData`, `mRData`, `fData`) 100% BIT-IDENTICAL
       (`realizedPool`, `insurance`, `adlLong`, `adlShort`, `oiLong`, `oiShort`, `rawBasisLong`, `rawBasisShort`)! -/
theorem p1_settleFirewallLoss_leg_firewall
    {dData mRData fData slotR posPnl loss posPnl' sf : UInt64} {allowBankrupt : Bool}
    {s s' : SvmState}
    (hL : UserSecurity.ValidLayout1 dData mRData fData)
    (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (h : Program.settleFirewallLoss dData mRData fData (Program.legPtrAt fData slotR) posPnl loss allowBankrupt s =
         .ok (posPnl', sf) s') :
    let lpR := Program.legPtrAt fData slotR
    let pnlBurned := if loss < posPnl then loss else posPnl
    let rem1 := loss - pnlBurned
    let freeCap := s.readU64 (fData + PflOff.capital)
    let freeDeb := if rem1 < freeCap then rem1 else freeCap
    let rem2 := rem1 - freeDeb
    let legLock := s.readU64 (lpR + LegOff.lockedMm)
    let lockDeb := if rem2 < legLock then rem2 else legLock
    let rawSf := rem2 - lockDeb
    posPnl'.toNat = posPnl.toNat - pnlBurned.toNat ∧
    (s'.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
    (s'.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat ∧
    lockDeb.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (s'.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat ∧
    pnlBurned.toNat + freeDeb.toNat + lockDeb.toNat + rawSf.toNat = loss.toNat ∧
    sf.toNat ≤ rawSf.toNat ∧
    (0 < rawSf.toNat → s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lpR + LegOff.lockedMm) = 0) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x →
      ¬ inSpanNat (fData + PflOff.capital) 8 x → ¬ inSpanNat (fData + PflOff.totalLockedMm) 8 x →
      ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s'.mem x = s.mem x) ∧
    (∀ slotB : UInt64, slotB.toNat < MAX_LEGS.toNat → slotB ≠ slotR →
      let lpB := Program.legPtrAt fData slotB
      (∀ x : UInt64, inSpanNat lpB PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      s'.readU64 (lpB + LegOff.lockedMm) = s.readU64 (lpB + LegOff.lockedMm) ∧
      s'.readU64 (lpB + LegOff.posPnl) = s.readU64 (lpB + LegOff.posPnl) ∧
      s'.readU64 (lpB + LegOff.rawBasis) = s.readU64 (lpB + LegOff.rawBasis) ∧
      s'.readU8  (lpB + LegOff.side) = s.readU8 (lpB + LegOff.side) ∧
      s'.readU64 (lpB + LegOff.entryK) = s.readU64 (lpB + LegOff.entryK)) ∧
    (∀ mBData : Ptr, ACC_MEM_LO.toNat ≤ mBData.toNat → mBData.toNat + MktOff.size.toNat < 2 ^ 64 →
      UserSecurity.spansDisjoint mBData MktOff.size dData DexOff.size →
      UserSecurity.spansDisjoint mBData MktOff.size mRData MktOff.size →
      UserSecurity.spansDisjoint mBData MktOff.size fData PflOff.size →
      (∀ x : UInt64, inSpanNat mBData MktOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.readU64 (mBData + MktOff.realizedPool) = s.readU64 (mBData + MktOff.realizedPool) ∧
      s'.readU64 (mBData + MktOff.insurance) = s.readU64 (mBData + MktOff.insurance) ∧
      s'.readU64 (mBData + MktOff.adlLong) = s.readU64 (mBData + MktOff.adlLong) ∧
      s'.readU64 (mBData + MktOff.adlShort) = s.readU64 (mBData + MktOff.adlShort) ∧
      s'.readU64 (mBData + MktOff.oiLong) = s.readU64 (mBData + MktOff.oiLong) ∧
      s'.readU64 (mBData + MktOff.oiShort) = s.readU64 (mBData + MktOff.oiShort) ∧
      s'.readU64 (mBData + MktOff.rawBasisLong) = s.readU64 (mBData + MktOff.rawBasisLong) ∧
      s'.readU64 (mBData + MktOff.rawBasisShort) = s.readU64 (mBData + MktOff.rawBasisShort)) := by
  let lpR := Program.legPtrAt fData slotR
  have hSl8 : slotR.toNat < 8 := hSlotR
  have hpLo : ACC_MEM_LO.toNat ≤ fData.toNat := UInt64.le_iff_toNat_le.mp hL.pLo
  have hp976 : fData.toNat + 976 < 2 ^ 64 := hL.pHi
  have hm416 : mRData.toNat + 416 < 2 ^ 64 := hL.mHi
  have hLpRNat := legPtrAt_toNat hL.pHi hSlotR
  have hRNW := legPtrAt_nw hL.pHi hSlotR
  have hr104 : lpR.toNat + 104 < 2 ^ 64 := hRNW
  have hCapNW := u64_add_nw (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  have hTotNW := u64_add_nw (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hLckNW := u64_add_nw (a := lpR) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hLpRLo : fData.toNat + 144 ≤ lpR.toNat := by rw [hLpRNat]; unfold legByteOff; have : PflOff.headerSize.toNat = 144 := rfl; omega
  have hLpRHi : lpR.toNat + 104 ≤ fData.toNat + 976 := by
    rw [hLpRNat]; unfold legByteOff; have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl; rw [hS, hH]; omega
  have hCapInPfl : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → inSpanNat fData PflOff.size.toNat x := fun x hx => by
    unfold inSpanNat at hx ⊢; rw [hCapNW] at hx; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hTotInPfl : ∀ x, inSpanNat (fData + PflOff.totalLockedMm) 8 x → inSpanNat fData PflOff.size.toNat x := fun x hx => by
    unfold inSpanNat at hx ⊢; rw [hTotNW] at hx; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLckInPfl : ∀ x, inSpanNat (lpR + LegOff.lockedMm) 8 x → inSpanNat fData PflOff.size.toNat x := fun x hx => by
    unfold inSpanNat at hx ⊢; rw [hLckNW] at hx; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hPflDisjD : ∀ x, inSpanNat fData PflOff.size.toNat x → ¬ inSpanNat dData DexOff.size.toNat x := fun x hx hD => by
    have hd := hL.dp; unfold UserSecurity.spansDisjoint at hd; unfold inSpanNat at hx hD; rcases hd with d | d <;> omega
  have hPflDisjM : ∀ x, inSpanNat fData PflOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x := fun x hx hM => by
    have hd := hL.mp; unfold UserSecurity.spansDisjoint at hd; unfold inSpanNat at hx hM; rcases hd with d | d <;> omega
  unfold Program.settleFirewallLoss at h
  let pnlBurned := if loss < posPnl then loss else posPnl
  let rem1 := loss - pnlBurned
  have hPBLeL : pnlBurned.toNat ≤ loss.toNat := by
    show (if loss < posPnl then loss else posPnl).toNat ≤ loss.toNat
    by_cases hc : loss < posPnl <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_refl _
    · have : ¬ loss.toNat < posPnl.toNat := fun ht => hc (UInt64.lt_iff_toNat_lt.mpr ht); omega
  have hPBLeP : pnlBurned.toNat ≤ posPnl.toNat := by
    show (if loss < posPnl then loss else posPnl).toNat ≤ posPnl.toNat
    by_cases hc : loss < posPnl <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
    · exact Nat.le_refl _
  let freeCap := s.readU64 (fData + PflOff.capital)
  let freeDeb := if rem1 < freeCap then rem1 else freeCap
  let rem2 := rem1 - freeDeb
  let legLock := s.readU64 (lpR + LegOff.lockedMm)
  let lockDeb := if rem2 < legLock then rem2 else legLock
  have hFdLeR1 : freeDeb.toNat ≤ rem1.toNat := by
    show (if rem1 < freeCap then rem1 else freeCap).toNat ≤ rem1.toNat
    by_cases hc : rem1 < freeCap <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_refl _
    · have : ¬ rem1.toNat < freeCap.toNat := fun ht => hc (UInt64.lt_iff_toNat_lt.mpr ht); omega
  have hFdLeFc : freeDeb.toNat ≤ freeCap.toNat := by
    show (if rem1 < freeCap then rem1 else freeCap).toNat ≤ freeCap.toNat
    by_cases hc : rem1 < freeCap <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
    · exact Nat.le_refl _
  have hLdLeR2 : lockDeb.toNat ≤ rem2.toNat := by
    show (if rem2 < legLock then rem2 else legLock).toNat ≤ rem2.toNat
    by_cases hc : rem2 < legLock <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_refl _
    · have : ¬ rem2.toNat < legLock.toNat := fun ht => hc (UInt64.lt_iff_toNat_lt.mpr ht); omega
  have hLdLeLl : lockDeb.toNat ≤ legLock.toNat := by
    show (if rem2 < legLock then rem2 else legLock).toNat ≤ legLock.toNat
    by_cases hc : rem2 < legLock <;> simp only [hc, ↓reduceIte]
    · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
    · exact Nat.le_refl _
  -- Step 4 continuation (from `writeOffShortfall` to `pure`):
  have hCont4 : ∀ (s5 : SvmState),
      (s5.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat →
      (s5.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat →
      lockDeb.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat →
      (s5.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat →
      (∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → ¬ inSpanNat (fData + PflOff.capital) 8 x →
            ¬ inSpanNat (fData + PflOff.totalLockedMm) 8 x → ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s5.mem x = s.mem x) →
      (do let sf' ← Program.writeOffShortfall mRData (rem2 - lockDeb) allowBankrupt
          let cashDebited := freeDeb + lockDeb
          if cashDebited > 0 then do Program.subU64At dData DexOff.totalCapital cashDebited; Program.creditMarketFromLoser dData mRData cashDebited
          pure (posPnl - pnlBurned, sf')) s5 = .ok (posPnl', sf) s' →
      posPnl' = posPnl - pnlBurned ∧ sf.toNat ≤ (rem2 - lockDeb).toNat ∧
      (∀ x, ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x → s'.mem x = s5.mem x) := by
    intro s5 _ _ _ _ _ k5
    obtain ⟨sf', s6, h6, k6⟩ := bind_ok_elim k5
    have ⟨hSfLe, _, hM6⟩ := writeOffShortfall_exact hL.mHi h6
    by_cases hcd : freeDeb + lockDeb > 0
    · simp only [hcd, ↓reduceIte] at k6
      obtain ⟨_, s7a, h7a, k7a⟩ := bind_ok_elim k6
      obtain ⟨_, s7b, h7b, k7b⟩ := bind_ok_elim k7a
      cases k7b
      have ⟨_, _, _, hM7a⟩ := subU64At_mem_outside (by have := hL.dHi; have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; omega) h7a
      have ⟨_, hM7b⟩ := creditMarketFromLoser_mem_outside hL.dHi hL.mHi h7b
      have hdo := u64_add_nw (a := dData) (b := DexOff.totalCapital) (by have := hL.dHi; have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      exact ⟨rfl, hSfLe, fun x hND hNM => (hM7b x hND hNM).trans ((hM7a x (fun hin => hND (by unfold inSpanNat at hin; rw [hdo] at hin; have : DexOff.totalCapital.toNat = 168 := rfl; have : DexOff.size.toNat = 208 := rfl; exact ⟨by omega, by omega⟩))).trans (hM6 x hNM))⟩
    · simp only [hcd, ↓reduceIte] at k6; cases k6
      exact ⟨rfl, hSfLe, fun x _ hNM => hM6 x hNM⟩
  have hpLo : ACC_MEM_LO.toNat ≤ fData.toNat := UInt64.le_iff_toNat_le.mp hL.pLo
  let PostS5 : Prop := ∃ s5 : SvmState,
        (s5.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat ∧
        (s5.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat ∧
        lockDeb.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
        (s5.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat ∧
        (∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → ¬ inSpanNat (fData + PflOff.capital) 8 x →
              ¬ inSpanNat (fData + PflOff.totalLockedMm) 8 x → ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s5.mem x = s.mem x) ∧
        posPnl' = posPnl - pnlBurned ∧ sf.toNat ≤ (rem2 - lockDeb).toNat ∧
        (∀ x, ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x → s'.mem x = s5.mem x)
  -- Peel step 1 (`if pnlBurned > 0`), step 2 (`if freeDeb > 0`), step 3 (`if lockDeb > 0`):
  have ⟨s5, hCap5, hLck5, hLdLeTot, hTot5, hM5, hPP', hSfLe, hM5'⟩ : PostS5 := by
    have hAfterS3 : ∀ (s3 : SvmState),
        (s3.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat →
        (∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → ¬ inSpanNat (fData + PflOff.capital) 8 x → s3.mem x = s.mem x) →
        (do let legLock3 ← loadU64 lpR LegOff.lockedMm
            let lockDeb3 := if rem2 < legLock3 then rem2 else legLock3
            if lockDeb3 > 0 then do storeU64 lpR LegOff.lockedMm (legLock3 - lockDeb3); Program.subU64At fData PflOff.totalLockedMm lockDeb3
            let sf' ← Program.writeOffShortfall mRData (rem2 - lockDeb3) allowBankrupt
            let cashDebited := freeDeb + lockDeb3
            if cashDebited > 0 then do Program.subU64At dData DexOff.totalCapital cashDebited; Program.creditMarketFromLoser dData mRData cashDebited
            pure (posPnl - pnlBurned, sf')) s3 = .ok (posPnl', sf) s' → PostS5 := by
      intro s3 hCap3 hM3 k3
      obtain ⟨legLock3, s4, h4, k4⟩ := bind_ok_elim k3; have ⟨hLl3, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
      have hLlEq : legLock3 = legLock := by
        rw [hLl3]; exact readU64_eq_of_memEqRange (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) fun x hx =>
          hM3 x (hPflDisjM x (hLckInPfl x ⟨hx.1, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩))
            (fun hc => by unfold inSpanNat at hc; unfold inSpan at hx; rw [hCapNW] at hc; rw [hLckNW] at hx; have : PflOff.capital.toNat = 88 := rfl; omega)
      subst hLlEq
      have hTotEqS3 : s3.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) fun x hx =>
          hM3 x (hPflDisjM x (hTotInPfl x ⟨hx.1, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩))
            (fun hc => by unfold inSpanNat at hc; unfold inSpan at hx; rw [hCapNW] at hc; rw [hTotNW] at hx; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      by_cases hld : lockDeb > 0
      · dsimp only [lockDeb] at hld; simp only [hld, ↓reduceIte] at k4
        obtain ⟨_, s4', h4', k4'⟩ := bind_ok_elim k4; have hs4' := UserSecurity.storeU64_ok_pure h4'
        obtain ⟨_, s5, h5', k5⟩ := bind_ok_elim k4'
        have ⟨_, hLeTot4', hTot5, hM5⟩ := subU64At_mem_outside (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) h5'
        have hOut4' : ∀ x, ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s4'.mem x = s3.mem x := fun x hN => by
          rw [hs4']; exact UserSecurity.mem_writeU64_outside_pure s3 _ x _ (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) hN
        have hTot4' : s4'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := by
          rw [← hTotEqS3]; exact readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by rw [hTotNW, hLckNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hOut4'
        have hCap4' : s4'.readU64 (fData + PflOff.capital) = s3.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) (Or.inl (by rw [hCapNW, hLckNW]; have : PflOff.capital.toNat = 88 := rfl; omega)) hOut4'
        have hCap5' : s5.readU64 (fData + PflOff.capital) = s4'.readU64 (fData + PflOff.capital) :=
          readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) (Or.inr (by rw [hCapNW, hTotNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hM5
        have hLck5' : s5.readU64 (lpR + LegOff.lockedMm) = s4'.readU64 (lpR + LegOff.lockedMm) :=
          readU64_eq_of_outside (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) (Or.inr (by rw [hTotNW, hLckNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hM5
        have hCap5v : (s5.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat := by rw [hCap5', hCap4']; exact hCap3
        have hLck5v : (s5.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat := by
          rw [hLck5', hs4', UserSecurity.readU64_writeU64_same_pure s3 _ _]; exact u64_sub_nw hLdLeLl
        have hLeTv : lockDeb.toNat ≤ (s.readU64 (fData + PflOff.totalLockedMm)).toNat := by rwa [hTot4'] at hLeTot4'
        have hTot5v : (s5.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat := by rw [hTot5, hTot4']
        have hM5v : ∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → ¬ inSpanNat (fData + PflOff.capital) 8 x →
            ¬ inSpanNat (fData + PflOff.totalLockedMm) 8 x → ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s5.mem x = s.mem x :=
          fun x hNM hNC hNT hNL => (hM5 x hNT).trans ((hOut4' x hNL).trans (hM3 x hNM hNC))
        have ⟨hPP, hSfL, hMF⟩ := hCont4 s5 hCap5v hLck5v hLeTv hTot5v hM5v k5
        exact ⟨s5, hCap5v, hLck5v, hLeTv, hTot5v, hM5v, hPP, hSfL, hMF⟩
      · have hld0 : lockDeb.toNat = 0 := by have : ¬ 0 < lockDeb.toNat := fun ht => hld (UInt64.lt_iff_toNat_lt.mpr ht); omega
        dsimp only [lockDeb] at hld; simp only [hld, ↓reduceIte] at k4
        have hLck3v : (s3.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat := by rw [← hLl3, hld0, Nat.sub_zero]
        have hTot3v : (s3.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat := by rw [hTotEqS3, hld0, Nat.sub_zero]
        have ⟨hPP, hSfL, hMF⟩ := hCont4 s3 hCap3 hLck3v (by omega) hTot3v (fun x hNM hNC _ _ => hM3 x hNM hNC) k4
        exact ⟨s3, hCap3, hLck3v, by omega, hTot3v, fun x hNM hNC _ _ => hM3 x hNM hNC, hPP, hSfL, hMF⟩
    have hAfterS1 : ∀ (s1 : SvmState),
        (∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → s1.mem x = s.mem x) →
        (do let freeCap1 ← loadU64 fData PflOff.capital
            let freeDeb1 := if rem1 < freeCap1 then rem1 else freeCap1
            if freeDeb1 > 0 then storeU64 fData PflOff.capital (freeCap1 - freeDeb1)
            let rem2' := rem1 - freeDeb1
            let legLock3 ← loadU64 lpR LegOff.lockedMm
            let lockDeb3 := if rem2' < legLock3 then rem2' else legLock3
            if lockDeb3 > 0 then do storeU64 lpR LegOff.lockedMm (legLock3 - lockDeb3); Program.subU64At fData PflOff.totalLockedMm lockDeb3
            let sf' ← Program.writeOffShortfall mRData (rem2' - lockDeb3) allowBankrupt
            let cashDebited := freeDeb1 + lockDeb3
            if cashDebited > 0 then do Program.subU64At dData DexOff.totalCapital cashDebited; Program.creditMarketFromLoser dData mRData cashDebited
            pure (posPnl - pnlBurned, sf')) s1 = .ok (posPnl', sf) s' → PostS5 := by
      intro s1 hM1 k1
      obtain ⟨freeCap1, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hFc1, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
      have hFcEq : freeCap1 = freeCap := by
        rw [hFc1]; exact readU64_eq_of_span hL.pHi (by decide) (fun x hx => hM1 x (hPflDisjM x hx))
      subst hFcEq
      by_cases hfd : freeDeb > 0
      · dsimp only [freeDeb] at hfd; simp only [hfd, ↓reduceIte] at k2
        obtain ⟨_, s3, h3, k3⟩ := bind_ok_elim k2; have hs3 := UserSecurity.storeU64_ok_pure h3
        exact hAfterS3 s3 (by rw [hs3, UserSecurity.readU64_writeU64_same_pure s1 _ _]; exact u64_sub_nw hFdLeFc)
          (fun x hNM hNC => by rw [hs3, UserSecurity.mem_writeU64_outside_pure s1 _ x _ (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) hNC]; exact hM1 x hNM) k3
      · have hfd0 : freeDeb.toNat = 0 := by have : ¬ 0 < freeDeb.toNat := fun ht => hfd (UInt64.lt_iff_toNat_lt.mpr ht); omega
        dsimp only [freeDeb] at hfd; simp only [hfd, ↓reduceIte] at k2
        exact hAfterS3 s1 (by rw [← hFc1, hfd0, Nat.sub_zero]) (fun x hNM _ => hM1 x hNM) k2
    by_cases hp : pnlBurned > 0
    · dsimp only [pnlBurned] at hp; simp only [hp, ↓reduceIte] at h
      obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h
      have ⟨_, _, _, hM1⟩ := subU64At_mem_outside (by have := hL.mHi; have : MktOff.totalPosPnl.toNat = 240 := rfl; have : MktOff.size.toNat = 416 := rfl; omega) h1
      have hmo := u64_add_nw (a := mRData) (b := MktOff.totalPosPnl) (by have := hL.mHi; have : MktOff.totalPosPnl.toNat = 240 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
      exact hAfterS1 s1 (fun x hNM => hM1 x fun hin => hNM (by unfold inSpanNat at hin; rw [hmo] at hin; have : MktOff.totalPosPnl.toNat = 240 := rfl; have : MktOff.size.toNat = 416 := rfl; exact ⟨by omega, by omega⟩)) k1
    · dsimp only [pnlBurned] at hp; simp only [hp, ↓reduceIte] at h
      exact hAfterS1 s (fun _ _ => rfl) h
  subst hPP'
  have hFrameAll : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x →
      ¬ inSpanNat (fData + PflOff.capital) 8 x → ¬ inSpanNat (fData + PflOff.totalLockedMm) 8 x →
      ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s'.mem x = s.mem x :=
    fun x _ hND hNM hNC hNT hNL => (hM5' x hND hNM).trans (hM5 x hNM hNC hNT hNL)
  have hCapFinal : (s'.readU64 (fData + PflOff.capital)).toNat = freeCap.toNat - freeDeb.toNat := by
    rw [readU64_eq_of_span hL.pHi (by decide) (fun x hx => hM5' x (hPflDisjD x hx) (hPflDisjM x hx))]; exact hCap5
  have hTotFinal : (s'.readU64 (fData + PflOff.totalLockedMm)).toNat = (s.readU64 (fData + PflOff.totalLockedMm)).toNat - lockDeb.toNat := by
    rw [readU64_eq_of_span hL.pHi (by decide) (fun x hx => hM5' x (hPflDisjD x hx) (hPflDisjM x hx))]; exact hTot5
  have hLckFinal : (s'.readU64 (lpR + LegOff.lockedMm)).toNat = legLock.toNat - lockDeb.toNat := by
    have hEq : s'.readU64 (lpR + LegOff.lockedMm) = s5.readU64 (lpR + LegOff.lockedMm) :=
      readU64_eq_of_memEqRange (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) fun x hx => by
        have hp := hLckInPfl x ⟨hx.1, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩
        exact hM5' x (hPflDisjD x hp) (hPflDisjM x hp)
    rw [hEq]; exact hLck5
  have hR1 : rem1.toNat = loss.toNat - pnlBurned.toNat := u64_sub_nw hPBLeL
  have hR2 : rem2.toNat = rem1.toNat - freeDeb.toNat := u64_sub_nw hFdLeR1
  have hSfN : (rem2 - lockDeb).toNat = rem2.toNat - lockDeb.toNat := u64_sub_nw hLdLeR2
  have hWaterfall : pnlBurned.toNat + freeDeb.toNat + lockDeb.toNat + (rem2 - lockDeb).toNat = loss.toNat := by omega
  have hZeroOnSf : 0 < (rem2 - lockDeb).toNat →
      s'.readU64 (fData + PflOff.capital) = 0 ∧ s'.readU64 (lpR + LegOff.lockedMm) = 0 := fun hPos => by
    have hFdEq : freeDeb.toNat = freeCap.toNat := by
      show (if rem1 < freeCap then rem1 else freeCap).toNat = freeCap.toNat
      by_cases hc : rem1 < freeCap
      · have hFdR : freeDeb.toNat = rem1.toNat := by show (if rem1 < freeCap then rem1 else freeCap).toNat = _; simp only [hc, ↓reduceIte]
        omega
      · simp only [hc, ↓reduceIte]
    have hLdEq : lockDeb.toNat = legLock.toNat := by
      show (if rem2 < legLock then rem2 else legLock).toNat = legLock.toNat
      by_cases hc : rem2 < legLock
      · have hLdR : lockDeb.toNat = rem2.toNat := by show (if rem2 < legLock then rem2 else legLock).toNat = _; simp only [hc, ↓reduceIte]
        omega
      · simp only [hc, ↓reduceIte]
    exact ⟨UInt64.toNat_inj.mp (by rw [hCapFinal, hFdEq, Nat.sub_self]; rfl),
           UInt64.toNat_inj.mp (by rw [hLckFinal, hLdEq, Nat.sub_self]; rfl)⟩
  refine ⟨u64_sub_nw hPBLeP, hCapFinal, hLckFinal, hLdLeTot, hTotFinal, hWaterfall, hSfLe, hZeroOnSf, hFrameAll, ?_, ?_⟩
  · intro slotB hSlotB hne
    have hBNW := legPtrAt_nw hL.pHi hSlotB
    have hLpBNat := legPtrAt_toNat hL.pHi hSlotB
    have hBInPfl : ∀ x, inSpanNat (Program.legPtrAt fData slotB) PflOff.legStride.toNat x → inSpanNat fData PflOff.size.toNat x := fun x hx => by
      unfold inSpanNat at hx ⊢; rw [hLpBNat] at hx; unfold legByteOff at hx
      have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl; have hZ : PflOff.size.toNat = 976 := rfl; have hM : MAX_LEGS.toNat = 8 := rfl; rw [hS, hH] at hx; rw [hZ]; omega
    have hMemB : ∀ x, inSpanNat (Program.legPtrAt fData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x := fun x hx => by
      have hp := hBInPfl x hx
      refine hFrameAll x (by unfold inSpanNat at hp; omega) (hPflDisjD x hp) (hPflDisjM x hp) ?_ ?_ ?_
      · intro hc; exact leg_disjoint_from_hdr hL.pHi hSlotB x hx (by unfold inSpanNat at hc ⊢; rw [hCapNW] at hc; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
      · intro ht; exact leg_disjoint_from_hdr hL.pHi hSlotB x hx (by unfold inSpanNat at ht ⊢; rw [hTotNW] at ht; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
      · intro hl; exact leg_inSpan_disjoint hL.pHi hSlotB hSlotR hne x hx (by unfold inSpanNat at hl ⊢; dsimp only [lpR] at hLckNW hl; rw [hLckNW] at hl; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    exact ⟨hMemB, readU64_eq_of_span hBNW (by decide) hMemB, readU64_eq_of_span hBNW (by decide) hMemB,
      readU64_eq_of_span hBNW (by decide) hMemB, readU8_eq_of_span hBNW (by decide) hMemB, readU64_eq_of_span hBNW (by decide) hMemB⟩
  · intro mBData hBLo hBNW hBD hBM hBP
    have hDisj : ∀ {b : Ptr} {sz : UInt64}, UserSecurity.spansDisjoint mBData MktOff.size b sz →
        ∀ x, inSpanNat mBData MktOff.size.toNat x → ¬ inSpanNat b sz.toNat x := fun hD x hx hb => by
      unfold UserSecurity.spansDisjoint at hD; unfold inSpanNat at hx hb; rcases hD with d | d <;> omega
    have hMemM : ∀ x, inSpanNat mBData MktOff.size.toNat x → s'.mem x = s.mem x := fun x hx =>
      hFrameAll x (by unfold inSpanNat at hx; omega) (hDisj hBD x hx) (hDisj hBM x hx)
        (fun hc => hDisj hBP x hx (hCapInPfl x hc)) (fun ht => hDisj hBP x hx (hTotInPfl x ht)) (fun hl => hDisj hBP x hx (hLckInPfl x hl))
    exact ⟨hMemM, readU64_eq_of_span hBNW (by decide) hMemM, readU64_eq_of_span hBNW (by decide) hMemM,
      readU64_eq_of_span hBNW (by decide) hMemM, readU64_eq_of_span hBNW (by decide) hMemM,
      readU64_eq_of_span hBNW (by decide) hMemM, readU64_eq_of_span hBNW (by decide) hMemM,
      readU64_eq_of_span hBNW (by decide) hMemM, readU64_eq_of_span hBNW (by decide) hMemM⟩

/-- Exact `totalLockedMm` firewall identity & other-leg bit-identity for `syncLegMargins`. -/
private theorem syncLegMargins_firewall
    {mData fData slotR curSlot : UInt64} {s s' : SvmState}
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hPLo : ACC_MEM_LO.toNat ≤ fData.toNat)
    (hIdx : slotR.toNat < MAX_LEGS.toNat)
    (hSpLo : 40 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.syncLegMargins mData fData slotR curSlot s = .ok () s') :
    let lpR := Program.legPtrAt fData slotR
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat fData PflOff.headerSize.toNat x →
      ¬ inSpanNat lpR PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
    (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
      (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
    (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 40 := by
  let lpR := Program.legPtrAt fData slotR
  have hSl8 : slotR.toNat < 8 := hIdx
  have hp976 : fData.toNat + 976 < 2 ^ 64 := hPNW
  have hLpRNat := legPtrAt_toNat hPNW hIdx
  have hRNW := legPtrAt_nw hPNW hIdx
  have hr104 : lpR.toNat + 104 < 2 ^ 64 := hRNW
  have hHNW : fData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; omega
  have hCapNW := u64_add_nw (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  have hTotNW := u64_add_nw (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hLckNW := u64_add_nw (a := lpR) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hLegLo : fData.toNat + 144 ≤ lpR.toNat := by rw [hLpRNat]; unfold legByteOff; have : PflOff.headerSize.toNat = 144 := rfl; omega
  have hLegHi : lpR.toNat + 104 ≤ fData.toNat + 976 := by
    rw [hLpRNat]; unfold legByteOff; have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl; rw [hS, hH]; omega
  let R : UInt64 → Prop := fun x => inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat lpR PflOff.legStride.toNat x
  have hCfs : CpiFreeSpec R 40 (Program.syncLegMargins mData fData slotR curSlot) := by
    have hHR : ∀ x, inSpanNat fData PflOff.headerSize.toNat x → R x := fun _ hx => Or.inl hx
    have hLR : ∀ x, inSpanNat lpR PflOff.legStride.toNat x → R x := fun _ hx => Or.inr hx
    unfold Program.syncLegMargins
    apply cfs_have
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 32) (by omega) (cfs_legEffectiveQty _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind_le (d1 := 16) (d2 := 16) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind_le (d1 := 16) (d2 := 0) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_have; apply cfs_have
    apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _; apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
    apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
    apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_ite
    · intro _; apply cfs_have
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_subU64At_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR); intro _
      exact cfs_addU64At_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR
    · intro _; apply cfs_ite
      · intro _; apply cfs_have; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
        apply cfs_ite
        · intro _
          apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR); intro _
          apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.headerSize.toNat) hHNW (by decide) hHR); intro _
          exact cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hLR
        · intro _; exact cfs_pure ()
      · intro _; exact cfs_pure ()
  have ⟨_, _, hSpLe, hSpDr, hMem⟩ := hCfs.2 s () s' hSpLo hSpHi h
  -- Prove the 2 exact rebalance conservation identities cleanly without touching `capital`/`totalLockedMm`/`lockedMm` in prefix:
  have hIds :
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat =
        (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ∧
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat := by
    let Rpre : UInt64 → Prop := fun x => inSpanNat (fData + PflOff.totalMm) 16 x ∨ inSpanNat lpR 96 x
    have hTm := u64_add_nw (a := fData) (b := PflOff.totalMm) (by have : PflOff.totalMm.toNat = 96 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hTi := u64_add_nw (a := fData) (b := PflOff.totalIm) (by have : PflOff.totalIm.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    have hL96NW : lpR.toNat + 96 ≤ 2 ^ 64 := by have : PflOff.legStride.toNat = 104 := rfl; omega
    have hPreCfs : CpiFreeSpec Rpre 40 (do
        let oldMm ← loadU64 lpR LegOff.cachedMm; let oldIm ← loadU64 lpR LegOff.cachedIm
        let eff ← Program.legEffectiveQty mData lpR
        let markP ← loadU64 mData MktOff.markPrice; let minMm ← loadU64 mData MktOff.minMm
        let newMm ← Program.computeMarginWithFloor eff markP (← loadU64 mData MktOff.mmBps) minMm
        let newIm ← Program.computeMarginWithFloor eff markP (← loadU64 mData MktOff.imBps) minMm
        let totMm ← loadU64 fData PflOff.totalMm; let totIm ← loadU64 fData PflOff.totalIm
        let newTotMm ← checkedAdd64 (if totMm >= oldMm then totMm - oldMm else 0) newMm
        let newTotIm ← checkedAdd64 (if totIm >= oldIm then totIm - oldIm else 0) newIm
        storeU64 fData PflOff.totalMm newTotMm; storeU64 fData PflOff.totalIm newTotIm
        storeU64 lpR LegOff.cachedMm newMm; storeU64 lpR LegOff.cachedIm newIm
        storeU64 lpR LegOff.lastRefreshSlot curSlot; storeU8 lpR LegOff.bankruptMark 0
        let po : UInt8 := if (← loadU64 mData MktOff.lastOracleSlot) == curSlot then 1 else 0
        storeU8 lpR LegOff.postOracle po; pure newMm) := by
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind_le (d1 := 8) (d2 := 32) (by omega) (cfs_legEffectiveQty _ _); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind_le (d1 := 16) (d2 := 16) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro newMm
      apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind_le (d1 := 16) (d2 := 0) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _; apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
      apply cfs_bind0 (cfs_storeU64_at (by rw [hTm]; have : PflOff.totalMm.toNat = 96 := rfl; omega) (fun _ hx => Or.inl ⟨hx.1, by have := hx.2; omega⟩)); intro _
      apply cfs_bind0 (cfs_storeU64_at (by rw [hTi]; have : PflOff.totalIm.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (fun _ hx => Or.inl (by unfold inSpanNat at hx ⊢; rw [hTi] at hx; rw [hTm]; have : PflOff.totalMm.toNat = 96 := rfl; have : PflOff.totalIm.toNat = 104 := rfl; omega))); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := 96) hL96NW (by decide) (fun _ hx => Or.inr hx)); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := 96) hL96NW (by decide) (fun _ hx => Or.inr hx)); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := 96) hL96NW (by decide) (fun _ hx => Or.inr hx)); intro _
      apply cfs_bind0 (cfs_storeU8_in (sz := 96) hL96NW (by decide) (fun _ hx => Or.inr hx)); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
      apply cfs_bind0 (cfs_storeU8_in (sz := 96) hL96NW (by decide) (fun _ hx => Or.inr hx)); intro _
      exact cfs_pure newMm
    unfold Program.syncLegMargins at h
    obtain ⟨_, s1, h1, k⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
    obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
    obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k
    obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
    obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
    obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
    obtain ⟨newMm, s7, h7, k⟩ := bind_ok_elim k
    obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h8; subst s8
    obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k
    obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
    obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
    obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h12; subst s12
    obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h13; subst s13
    obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k
    obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k
    obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k
    obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
    obtain ⟨_, sMid, h21, k⟩ := bind_ok_elim k
    have hRunPre : (do
        let oldMm ← loadU64 lpR LegOff.cachedMm; let oldIm ← loadU64 lpR LegOff.cachedIm
        let eff ← Program.legEffectiveQty mData lpR
        let markP ← loadU64 mData MktOff.markPrice; let minMm ← loadU64 mData MktOff.minMm
        let newMm ← Program.computeMarginWithFloor eff markP (← loadU64 mData MktOff.mmBps) minMm
        let newIm ← Program.computeMarginWithFloor eff markP (← loadU64 mData MktOff.imBps) minMm
        let totMm ← loadU64 fData PflOff.totalMm; let totIm ← loadU64 fData PflOff.totalIm
        let newTotMm ← checkedAdd64 (if totMm >= oldMm then totMm - oldMm else 0) newMm
        let newTotIm ← checkedAdd64 (if totIm >= oldIm then totIm - oldIm else 0) newIm
        storeU64 fData PflOff.totalMm newTotMm; storeU64 fData PflOff.totalIm newTotIm
        storeU64 lpR LegOff.cachedMm newMm; storeU64 lpR LegOff.cachedIm newIm
        storeU64 lpR LegOff.lastRefreshSlot curSlot; storeU8 lpR LegOff.bankruptMark 0
        let po : UInt8 := if (← loadU64 mData MktOff.lastOracleSlot) == curSlot then 1 else 0
        storeU8 lpR LegOff.postOracle po; pure newMm) s = .ok newMm sMid := by
      change (loadU64 lpR LegOff.cachedMm >>= fun _ => _) s = _; rw [bind_ok_iff]; refine ⟨_, s, h1, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s, h2, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s3, h3, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s3, h4, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s3, h5, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s3, h6, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s7, h7, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s7, h8, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s9, h9, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s9, h10, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s9, h11, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s9, h12, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s9, h13, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s14, h14, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s15, h15, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s16, h16, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s17, h17, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s18, h18, ?_⟩; rw [bind_ok_iff]; refine ⟨_, s19, h19, ?_⟩
      rw [bind_ok_iff]; refine ⟨_, s19, h20, ?_⟩; rw [bind_ok_iff]; refine ⟨_, sMid, h21, rfl⟩
    have ⟨_, _, _, _, hMMid⟩ := hPreCfs.2 s newMm sMid hSpLo hSpHi hRunPre
    have hNotPre : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 < 2 ^ 64 →
        (∀ x, inSpanNat p 8 x → ¬ Rpre x) → sMid.readU64 p = s.readU64 p := fun p hlo hnw hnp =>
      readU64_eq_of_memEqRange (Nat.le_of_lt hnw) fun x hx => hMMid x (by unfold inSpan at hx; omega) (hnp x ⟨hx.1, by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega⟩)
    have hCapM : sMid.readU64 (fData + PflOff.capital) = s.readU64 (fData + PflOff.capital) :=
      hNotPre _ (by rw [hCapNW]; omega) (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx hr => by
        unfold inSpanNat at hx; rw [hCapNW] at hx; rcases hr with h1 | h2 <;> unfold inSpanNat at *
        · rw [hTm] at h1; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalMm.toNat = 96 := rfl; omega
        · have : PflOff.capital.toNat = 88 := rfl; omega
    have hTotM : sMid.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
      hNotPre _ (by rw [hTotNW]; omega) (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) fun x hx hr => by
        unfold inSpanNat at hx; rw [hTotNW] at hx; rcases hr with h1 | h2 <;> unfold inSpanNat at *
        · rw [hTm] at h1; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.totalMm.toNat = 96 := rfl; omega
        · have : PflOff.totalLockedMm.toNat = 16 := rfl; omega
    have hLckM : sMid.readU64 (lpR + LegOff.lockedMm) = s.readU64 (lpR + LegOff.lockedMm) :=
      hNotPre _ (by rw [hLckNW]; omega) (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) fun x hx hr => by
        unfold inSpanNat at hx; rw [hLckNW] at hx; rcases hr with h1 | h2 <;> unfold inSpanNat at *
        · rw [hTm] at h1; have : PflOff.totalMm.toNat = 96 := rfl; omega
        · have : LegOff.lockedMm.toNat = 96 := rfl; omega
    obtain ⟨oldLock, s22, h22, k⟩ := bind_ok_elim k; have ⟨hOlEq, _⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
    by_cases hGt : oldLock > newMm
    · simp only [hGt, ↓reduceIte] at k
      have hRelN : (oldLock - newMm).toNat = oldLock.toNat - newMm.toNat := u64_sub_nw (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hGt))
      obtain ⟨_, sA, hA, k⟩ := bind_ok_elim k; have hsA := UserSecurity.storeU64_ok_pure hA
      obtain ⟨_, sB, hB, k⟩ := bind_ok_elim k
      have ⟨_, hRelLeT, hTotB, hMB⟩ := subU64At_mem_outside (by have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) hB
      have ⟨_, hCapC, hMC⟩ := addU64At_mem_outside (by have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) k
      have hOutA : ∀ x, ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → sA.mem x = sMid.mem x := fun x hN => by
        rw [hsA]; exact UserSecurity.mem_writeU64_outside_pure sMid _ x _ (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) hN
      have hTotA : sA.readU64 (fData + PflOff.totalLockedMm) = sMid.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inl (by rw [hTotNW, hLckNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hOutA
      have hCapA : sA.readU64 (fData + PflOff.capital) = sMid.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inl (by rw [hCapNW, hLckNW]; have : PflOff.capital.toNat = 88 := rfl; omega)) hOutA
      have hCapB : sB.readU64 (fData + PflOff.capital) = sA.readU64 (fData + PflOff.capital) :=
        readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inr (by rw [hCapNW, hTotNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hMB
      have hTotC : s'.readU64 (fData + PflOff.totalLockedMm) = sB.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inl (by rw [hTotNW, hCapNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega)) hMC
      have hLckB : sB.readU64 (lpR + LegOff.lockedMm) = sA.readU64 (lpR + LegOff.lockedMm) :=
        readU64_eq_of_outside (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (Or.inr (by rw [hTotNW, hLckNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hMB
      have hLckC : s'.readU64 (lpR + LegOff.lockedMm) = newMm := by
        rw [readU64_eq_of_outside (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (Or.inr (by rw [hCapNW, hLckNW]; have : PflOff.capital.toNat = 88 := rfl; omega)) hMC,
            hLckB, hsA, UserSecurity.readU64_writeU64_same_pure sMid _ _]
      rw [hTotC, hTotB, hTotA, hTotM, hCapC, hCapB, hCapA, hCapM, hLckC, ← hLckM, ← hOlEq]
      rw [hTotA, hTotM] at hRelLeT; rw [hRelN] at hRelLeT ⊢
      have hLt : newMm.toNat < oldLock.toNat := UInt64.lt_iff_toNat_lt.mp hGt; exact ⟨by omega, by omega⟩
    · simp only [hGt, ↓reduceIte] at k
      by_cases hLt : newMm > oldLock
      · simp only [hLt, ↓reduceIte] at k
        obtain ⟨freeCap, sF, hF, k⟩ := bind_ok_elim k; have ⟨hFcEq, _⟩ := UserSecurity.loadU64_ok_pure hF; subst sF
        let topUp := if newMm - oldLock < freeCap then newMm - oldLock else freeCap
        have hTuLeF : topUp.toNat ≤ freeCap.toNat := by
          show (if newMm - oldLock < freeCap then newMm - oldLock else freeCap).toNat ≤ freeCap.toNat
          by_cases hc : newMm - oldLock < freeCap <;> simp only [hc, ↓reduceIte]
          · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
          · exact Nat.le_refl _
        have hTuLeN : topUp.toNat ≤ newMm.toNat - oldLock.toNat := by
          have hSub := u64_sub_nw (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))
          show (if newMm - oldLock < freeCap then newMm - oldLock else freeCap).toNat ≤ newMm.toNat - oldLock.toNat
          by_cases hc : newMm - oldLock < freeCap <;> simp only [hc, ↓reduceIte]
          · omega
          · have : ¬ (newMm - oldLock).toNat < freeCap.toNat := fun ht => hc (UInt64.lt_iff_toNat_lt.mpr ht); omega
        by_cases hTuPos : topUp > 0
        · dsimp only [topUp] at hTuPos; simp only [hTuPos, ↓reduceIte] at k
          obtain ⟨_, sA, hA, k⟩ := bind_ok_elim k; have hsA := UserSecurity.storeU64_ok_pure hA
          obtain ⟨_, sB, hB, k⟩ := bind_ok_elim k
          have ⟨_, hTotB, hMB⟩ := addU64At_mem_outside (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) hB
          have hsC := UserSecurity.storeU64_ok_pure k
          have hOutA : ∀ x, ¬ inSpanNat (fData + PflOff.capital) 8 x → sA.mem x = sMid.mem x := fun x hN => by
            rw [hsA]; exact UserSecurity.mem_writeU64_outside_pure sMid _ x _ (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) hN
          have hOutC : ∀ x, ¬ inSpanNat (lpR + LegOff.lockedMm) 8 x → s'.mem x = sB.mem x := fun x hN => by
            rw [hsC]; exact UserSecurity.mem_writeU64_outside_pure sB _ x _ (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) hN
          have hTotA : sA.readU64 (fData + PflOff.totalLockedMm) = sMid.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by rw [hTotNW, hCapNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.capital.toNat = 88 := rfl; omega)) hOutA
          have hTotC : s'.readU64 (fData + PflOff.totalLockedMm) = sB.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by rw [hTotNW, hLckNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hOutC
          have hCapB : sB.readU64 (fData + PflOff.capital) = sA.readU64 (fData + PflOff.capital) :=
            readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) (Or.inr (by rw [hCapNW, hTotNW]; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hMB
          have hCapC : s'.readU64 (fData + PflOff.capital) = freeCap - topUp := by
            rw [readU64_eq_of_outside (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) (Or.inl (by rw [hCapNW, hLckNW]; have : PflOff.capital.toNat = 88 := rfl; omega)) hOutC,
                hCapB, hsA, UserSecurity.readU64_writeU64_same_pure sMid _ _]
          have hLckC : s'.readU64 (lpR + LegOff.lockedMm) = oldLock + topUp := by
            rw [hsC, UserSecurity.readU64_writeU64_same_pure sB _ _]
          have hLtN : oldLock.toNat < newMm.toNat := UInt64.lt_iff_toNat_lt.mp hLt
          have hAddL : (oldLock + topUp).toNat = oldLock.toNat + topUp.toNat := u64_add_nw (by have := newMm.toNat_lt; omega)
          rw [hCapC, hTotC, hTotB, hTotA, hTotM, hLckC, hAddL, u64_sub_nw hTuLeF]
          dsimp only [topUp] at hTuLeF ⊢
          rw [hFcEq, hCapM] at hTuLeF ⊢; rw [← hLckM, ← hOlEq]; exact ⟨by omega, by omega⟩
        · dsimp only [topUp] at hTuPos; simp only [hTuPos, ↓reduceIte] at k; cases k; rw [hCapM, hTotM, hLckM]; exact ⟨rfl, rfl⟩
      · simp only [hLt, ↓reduceIte] at k; cases k; rw [hCapM, hTotM, hLckM]; exact ⟨rfl, rfl⟩
  exact ⟨fun x hx hNH hNL => hMem x hx (fun hr => hr.elim hNH hNL), hIds.1, hIds.2, hSpLe, hSpDr⟩

/-- Fast, zero-overhead `CpiFreeSpec` for `realizeWinnerPnl` writing ONLY `dData`, `mData`, and `fData + PflOff.capital`. -/
private theorem cfs_realizeWinnerPnl_cap_only {R : UInt64 → Prop} {dData mData fData posPnl curSlot : Ptr} (forceHaircut : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + 352 ≤ 2 ^ 64)
    (hCapNW : (fData + PflOff.capital).toNat + 8 ≤ 2 ^ 64)
    (hDex : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hMkt : ∀ x, inSpanNat mData 352 x → R x)
    (hCap : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → R x) :
    CpiFreeSpec R 8 (Program.realizeWinnerPnl dData mData fData posPnl curSlot forceHaircut) := by
  have hFront : ∀ rPool totPnl availIns : UInt64,
      CpiFreeSpec R 0 (Program.realizeFrontedPnl dData mData fData posPnl rPool totPnl availIns) := fun rPool totPnl availIns => by
    unfold Program.realizeFrontedPnl
    refine cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_ite (fun _ => ?_) (fun _ => cfs_pure posPnl)
    exact cfs_have (cfs_have (cfs_jp1 (d2 := 0) (fun _ =>
      cfs_jp1 (d2 := 0) (fun _ =>
        cfs_bind0 (cfs_addU64At_at hCapNW hCap) fun _ =>
        cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp2 =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
        cfs_bind0 (cfs_addU64At_in (sz := 352) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
      cfs_ite (fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()))
  unfold Program.realizeWinnerPnl
  refine cfs_ite (fun _ => cfs_le (by omega) (cfs_pure 0)) fun _ =>
    cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
    cfs_bind0 (cfs_loadU8 mData _) fun _ => cfs_ite (fun _ => ?_) (fun _ => ?_)
  · refine cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_have (
      cfs_ite (fun _ => cfs_le (by omega) (cfs_pure posPnl)) fun _ =>
        cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_pure 0) fun _ hjp2 =>
            cfs_ite (fun _ => cfs_bind0 (cfs_storeU8_in (sz := 352) hMNW (by decide) hMkt) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (cfs_addU64At_at hCapNW hCap) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ())
  · refine cfs_ite (fun _ => ?_) (fun _ => ?_)
    · exact cfs_bind_r0 (cfs_haircutPayoutU64 _ _ _) fun _ =>
        cfs_jp1 (d2 := 0) (fun _ => cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ => cfs_pure 0) fun _ hjp1 =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := 352) hMNW (by decide) hMkt) fun _ =>
          cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) fun _ =>
          cfs_bind0 (cfs_addU64At_at hCapNW hCap) fun _ =>
          cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hDex) hjp1) fun _ => hjp1 ()
    · exact cfs_bind0 (cfs_loadU16 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_have (cfs_bind0 (cfs_loadU8 mData _) fun _ =>
        cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
        cfs_ite (fun _ =>
          cfs_bind0 (cfs_loadU64 mData _) fun _ => cfs_bind0 (cfs_loadU64 mData _) fun _ =>
          cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
          cfs_jp1 (d2 := 0) (fun _ => cfs_have (hFront _ _ _)) fun _ hjp =>
          cfs_ite (fun _ => cfs_le (by omega) (cfs_bind0 (cfs_pure _) hjp)) fun _ =>
            cfs_bind_r0 (cfs_mulDiv64 _ _ _) hjp)
          fun _ => cfs_le (by omega) (cfs_pure posPnl))

/-- **P1 (`p1_settleAndRefreshLeg_leg_firewall`)**:
    Directly on compiled `Program.settleAndRefreshLeg dData mRData fData slotR curSlot forceHaircut allowBankrupt`:
    1. Exact memory write footprint: ONLY `dData[0..208]`, `mRData[0..416]`, `fData[0..144]` (header),
       and `leg[slotR][0..104]` are ever written!
    2. EVERY OTHER leg `slotB ≠ slotR` (`< 8`) is 100% BIT-IDENTICAL across all 104 bytes
       (`lockedMm`, `posPnl`, `rawBasis`, `side`, `entryK`, ...).
    3. Exact `totalLockedMm` firewall identity:
       `totalLockedMm' + leg[slotR].lockedMm = totalLockedMm + leg[slotR].lockedMm'`,
       and total portfolio collateral drop is strictly bounded by `freeCap + leg[slotR].lockedMm`! -/
theorem p1_settleAndRefreshLeg_leg_firewall
    {dData mRData fData slotR curSlot sf : UInt64} {forceHaircut allowBankrupt : Bool}
    {s s' : SvmState}
    (hL : UserSecurity.ValidLayout1 dData mRData fData)
    (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hSpLo : 80 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.settleAndRefreshLeg dData mRData fData slotR curSlot forceHaircut allowBankrupt s = .ok sf s') :
    let lpR := Program.legPtrAt fData slotR
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x →
      ¬ inSpanNat fData PflOff.headerSize.toNat x → ¬ inSpanNat lpR PflOff.legStride.toNat x →
      s'.mem x = s.mem x) ∧
    (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
      (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat ∧
    (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat ≤
      (s'.readU64 (fData + PflOff.capital)).toNat + (s'.readU64 (fData + PflOff.totalLockedMm)).toNat +
      ((s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat) ∧
    (∀ slotB : UInt64, slotB.toNat < MAX_LEGS.toNat → slotB ≠ slotR →
      let lpB := Program.legPtrAt fData slotB
      (∀ x : UInt64, inSpanNat lpB PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      s'.readU64 (lpB + LegOff.lockedMm) = s.readU64 (lpB + LegOff.lockedMm) ∧
      s'.readU64 (lpB + LegOff.posPnl) = s.readU64 (lpB + LegOff.posPnl) ∧
      s'.readU64 (lpB + LegOff.rawBasis) = s.readU64 (lpB + LegOff.rawBasis) ∧
      s'.readU8  (lpB + LegOff.side) = s.readU8 (lpB + LegOff.side) ∧
      s'.readU64 (lpB + LegOff.entryK) = s.readU64 (lpB + LegOff.entryK)) := by
  let lpR := Program.legPtrAt fData slotR
  have hSl8 : slotR.toNat < 8 := hSlotR
  have hpLo : ACC_MEM_LO.toNat ≤ fData.toNat := UInt64.le_iff_toNat_le.mp hL.pLo
  have hp976 : fData.toNat + 976 < 2 ^ 64 := hL.pHi
  have hm416 : mRData.toNat + 416 < 2 ^ 64 := hL.mHi
  have hLpRNat := legPtrAt_toNat hL.pHi hSlotR
  have hRNW := legPtrAt_nw hL.pHi hSlotR
  have hr104 : lpR.toNat + 104 < 2 ^ 64 := hRNW
  have hCapNW := u64_add_nw (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  have hTotNW := u64_add_nw (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hLckNW := u64_add_nw (a := lpR) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hLegLo : fData.toNat + 144 ≤ lpR.toNat := by rw [hLpRNat]; unfold legByteOff; have : PflOff.headerSize.toNat = 144 := rfl; omega
  have hLegHi : lpR.toNat + 104 ≤ fData.toNat + 976 := by
    rw [hLpRNat]; unfold legByteOff; have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl; rw [hS, hH]; omega
  have hDisjD : ∀ x, inSpanNat fData PflOff.size.toNat x → ¬ inSpanNat dData DexOff.size.toNat x := fun x hx hD => by
    have hd := hL.dp; unfold UserSecurity.spansDisjoint at hd; unfold inSpanNat at hx hD; rcases hd with d | d <;> omega
  have hDisjM : ∀ x, inSpanNat fData PflOff.size.toNat x → ¬ inSpanNat mRData MktOff.size.toNat x := fun x hx hM => by
    have hd := hL.mp; unfold UserSecurity.spansDisjoint at hd; unfold inSpanNat at hx hM; rcases hd with d | d <;> omega
  let R : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mRData MktOff.size.toNat x ∨
    inSpanNat fData PflOff.headerSize.toNat x ∨ inSpanNat lpR PflOff.legStride.toNat x
  have hRealizeLock : ∀ {sA sB : SvmState} {pIn pOut : UInt64},
      8 ≤ sA.stackSp.toNat → sA.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.realizeWinnerPnl dData mRData fData pIn curSlot forceHaircut sA = .ok pOut sB →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → sB.mem x = sA.mem x) ∧
      sB.readU64 (fData + PflOff.totalLockedMm) = sA.readU64 (fData + PflOff.totalLockedMm) ∧
      sB.readU64 (lpR + LegOff.lockedMm) = sA.readU64 (lpR + LegOff.lockedMm) ∧
      sB.stackSp.toNat ≤ sA.stackSp.toNat ∧ sA.stackSp.toNat ≤ sB.stackSp.toNat + 8 := by
    intro sA sB pIn pOut hlo hhi hR
    let Rw : UInt64 → Prop := fun x =>
      inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mRData MktOff.size.toNat x ∨ inSpanNat (fData + PflOff.capital) 8 x
    have hCfsW : CpiFreeSpec Rw 8 (Program.realizeWinnerPnl dData mRData fData pIn curSlot forceHaircut) :=
      cfs_realizeWinnerPnl_cap_only forceHaircut (Nat.le_of_lt hL.dHi)
        (by omega)
        (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega)
        (fun _ hx => Or.inl hx) (fun _ hx => Or.inr (Or.inl ⟨hx.1, by have := hx.2; have : MktOff.size.toNat = 416 := rfl; omega⟩))
        (fun _ hx => Or.inr (Or.inr hx))
    have ⟨_, _, hLe, hDr, hMw⟩ := hCfsW.2 sA pOut sB hlo hhi hR
    refine ⟨fun x hx hNR => hMw x hx (fun hrw => hNR (hrw.elim Or.inl (fun bc => bc.elim (fun b => Or.inr (Or.inl b))
      (fun c => Or.inr (Or.inr (Or.inl (by unfold inSpanNat at c ⊢; rw [hCapNW] at c; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega))))))), ?_, ?_, hLe, hDr⟩
    · exact readU64_eq_of_memEqRange (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) fun x hx => by
        have hp : inSpanNat fData PflOff.size.toNat x := by unfold inSpan at hx; rw [hTotNW] at hx; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨by omega, by omega⟩
        exact hMw x (by unfold inSpanNat at hp; omega) fun hrw => by
          rcases hrw with a | b | c
          · exact hDisjD x hp a
          · exact hDisjM x hp b
          · unfold inSpanNat at c; unfold inSpan at hx; rw [hCapNW] at c; rw [hTotNW] at hx; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
    · exact readU64_eq_of_memEqRange (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) fun x hx => by
        have hp : inSpanNat fData PflOff.size.toNat x := by unfold inSpan at hx; rw [hLckNW] at hx; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.size.toNat = 976 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨by omega, by omega⟩
        exact hMw x (by unfold inSpanNat at hp; omega) fun hrw => by
          rcases hrw with a | b | c
          · exact hDisjD x hp a
          · exact hDisjM x hp b
          · unfold inSpanNat at c; unfold inSpan at hx; rw [hCapNW] at c; rw [hLckNW] at hx; have : PflOff.capital.toNat = 88 := rfl; omega
  have hTail : ∀ (sA : SvmState) (ppA sfA : UInt64),
      56 ≤ sA.stackSp.toNat → sA.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → sA.mem x = s.mem x) →
      (sA.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (sA.readU64 (lpR + LegOff.lockedMm)).toNat →
      (do let ppB ← Program.realizeWinnerPnl dData mRData fData ppA curSlot forceHaircut
          storeU64 lpR LegOff.posPnl ppB; Program.syncLegMargins mRData fData slotR curSlot; pure sfA) sA = .ok sf s' →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x) ∧
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat := by
    intro sA ppA sfA hloA hhiA hMA hIdA hT
    obtain ⟨ppB, sB, hB, kB⟩ := bind_ok_elim hT
    have ⟨hMB, hTotB, hLckB, hSpLeB, hSpDrB⟩ := hRealizeLock (by omega) hhiA hB
    obtain ⟨_, sC, hC, kC⟩ := bind_ok_elim kB; have hsC := UserSecurity.storeU64_ok_pure hC
    obtain ⟨_, sD, hD, kD⟩ := bind_ok_elim kC; cases kD
    have hPnlNW := u64_add_nw (a := lpR) (b := LegOff.posPnl) (by have : LegOff.posPnl.toNat = 64 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    have hOutC : ∀ x, ¬ inSpanNat (lpR + LegOff.posPnl) 8 x → sC.mem x = sB.mem x := fun x hN => by
      rw [hsC]; exact UserSecurity.mem_writeU64_outside_pure sB _ x _ (by rw [hPnlNW]; have : LegOff.posPnl.toNat = 64 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) hN
    have hTotC : sC.readU64 (fData + PflOff.totalLockedMm) = sB.readU64 (fData + PflOff.totalLockedMm) :=
      readU64_eq_of_outside (by rw [hTotNW]; have := hL.pHi; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inl (by rw [hTotNW, hPnlNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hOutC
    have hLckC : sC.readU64 (lpR + LegOff.lockedMm) = sB.readU64 (lpR + LegOff.lockedMm) :=
      readU64_eq_of_outside (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (Or.inr (by rw [hLckNW, hPnlNW]; have : LegOff.posPnl.toNat = 64 := rfl; have : LegOff.lockedMm.toNat = 96 := rfl; omega)) hOutC
    have hSpC : sC.stackSp = sB.stackSp := by rw [hsC]; rfl
    have ⟨hMD, _, hIdD, _, _⟩ := syncLegMargins_firewall hL.pHi hL.pLo hSlotR (by rw [hSpC]; omega) (by rw [hSpC]; omega) hD
    refine ⟨fun x hx hNR => (hMD x hx (fun hh => hNR (Or.inr (Or.inr (Or.inl hh)))) (fun hl => hNR (Or.inr (Or.inr (Or.inr hl))))).trans
      ((hOutC x fun hp => hNR (Or.inr (Or.inr (Or.inr (by unfold inSpanNat at hp ⊢; rw [hPnlNW] at hp; have : LegOff.posPnl.toNat = 64 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega))))).trans
        ((hMB x hx hNR).trans (hMA x hx hNR))), ?_⟩
    rw [hTotC, hTotB, hLckC, hLckB] at hIdD; dsimp only [lpR] at hIdA hIdD ⊢; omega
  have hMain : (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x) ∧
      (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
        (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat := by
    unfold Program.settleAndRefreshLeg at h
    obtain ⟨side, s1, h1, k⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h1; subst s1
    obtain ⟨rawB, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h2; subst s2
    obtain ⟨pp0, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
    by_cases hActive : (side != SIDE_FLAT && decide (rawB > 0)) = true
    · simp only [hActive, ↓reduceIte] at k
      obtain ⟨kSide, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
      obtain ⟨entryK, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
      have hAfterEK : ∀ (s6 : SvmState) (pp6 sf6 : UInt64),
          64 ≤ s6.stackSp.toNat → s6.stackSp.toNat ≤ STACK_MEM_HI.toNat →
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s6.mem x = s.mem x) →
          (s6.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
            (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s6.readU64 (lpR + LegOff.lockedMm)).toNat →
          (do storeU64 lpR LegOff.entryK kSide
              let ppB ← Program.realizeWinnerPnl dData mRData fData pp6 curSlot forceHaircut
              storeU64 lpR LegOff.posPnl ppB; Program.syncLegMargins mRData fData slotR curSlot; pure sf6) s6 = .ok sf s' →
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x) ∧
          (s'.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
            (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s'.readU64 (lpR + LegOff.lockedMm)).toNat := by
        intro s6 pp6 sf6 hlo6 hhi6 hM6 hId6 k6
        obtain ⟨_, s7, h7, k7⟩ := bind_ok_elim k6; have hs7 := UserSecurity.storeU64_ok_pure h7
        have hEkNW := u64_add_nw (a := lpR) (b := LegOff.entryK) (by have : LegOff.entryK.toNat = 56 := rfl; omega)
        have hOut7 : ∀ x, ¬ inSpanNat (lpR + LegOff.entryK) 8 x → s7.mem x = s6.mem x := fun x hN => by
          rw [hs7]; exact UserSecurity.mem_writeU64_outside_pure s6 _ x _ (by rw [hEkNW]; have : LegOff.entryK.toNat = 56 := rfl; omega) hN
        have hTot7 : s7.readU64 (fData + PflOff.totalLockedMm) = s6.readU64 (fData + PflOff.totalLockedMm) :=
          readU64_eq_of_outside (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) (Or.inl (by rw [hTotNW, hEkNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)) hOut7
        have hLck7 : s7.readU64 (lpR + LegOff.lockedMm) = s6.readU64 (lpR + LegOff.lockedMm) :=
          readU64_eq_of_outside (by rw [hLckNW]; have : LegOff.lockedMm.toNat = 96 := rfl; omega) (Or.inr (by rw [hLckNW, hEkNW]; have : LegOff.entryK.toNat = 56 := rfl; have : LegOff.lockedMm.toNat = 96 := rfl; omega)) hOut7
        have hSp7 : s7.stackSp = s6.stackSp := by rw [hs7]; rfl
        exact hTail s7 pp6 sf6 (by rw [hSp7]; omega) (by rw [hSp7]; omega)
          (fun x hx hNR => (hOut7 x fun he => hNR (Or.inr (Or.inr (Or.inr (by unfold inSpanNat at he ⊢; rw [hEkNW] at he; have : LegOff.entryK.toNat = 56 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega))))).trans (hM6 x hx hNR))
          (by rw [hTot7, hLck7]; exact hId6) k7
      by_cases hGain : kSide > entryK
      · simp only [hGain, ↓reduceIte] at k
        obtain ⟨rawGain, s6, h6, k⟩ := bind_ok_elim k
        have ⟨_, _, hLe6, hDr6, hM6⟩ := (cfs_mulDiv64Sat (R := fun _ => False) _ _ _).2 s rawGain s6 (by omega) hSpHi h6
        obtain ⟨pp6, s7, h7, k⟩ := bind_ok_elim k
        have ⟨_, _, hLe7, _, hM7⟩ := (cfs_creditSatGain_in (R := fun x => inSpanNat mRData MktOff.size.toNat x)
          (by omega) (fun _ hx => ⟨hx.1, by have := hx.2; have : MktOff.size.toNat = 416 := rfl; omega⟩)).2 s6 pp6 s7 (by omega) (by omega) h7
        have hPfl7 : ∀ x, inSpanNat fData PflOff.size.toNat x → s7.mem x = s.mem x := fun x hx =>
          (hM7 x (by unfold inSpanNat at hx; omega) (hDisjM x hx)).trans (hM6 x (by unfold inSpanNat at hx; omega) id)
        have hTot7 : s7.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) := readU64_eq_of_span hL.pHi (by decide) hPfl7
        have hLck7 : s7.readU64 (lpR + LegOff.lockedMm) = s.readU64 (lpR + LegOff.lockedMm) :=
          readU64_eq_of_span hRNW (by decide) (fun x hx => hPfl7 x (by unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
        exact hAfterEK s7 pp6 0 (by omega) (by omega) (fun x hx hNR => (hM7 x hx (fun hm => hNR (Or.inr (Or.inl hm)))).trans (hM6 x hx id)) (by rw [hTot7, hLck7]) k
      · simp only [hGain, ↓reduceIte] at k
        by_cases hLoss : entryK > kSide
        · simp only [hLoss, ↓reduceIte] at k
          obtain ⟨loss, s6, h6, k⟩ := bind_ok_elim k
          have ⟨_, _, hLe6, hDr6, hM6⟩ := (cfs_mulDiv64CeilSat (R := fun _ => False) _ _ _).2 s loss s6 (by omega) hSpHi h6
          obtain ⟨prevF, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h7; subst s7
          obtain ⟨⟨pp', sf'⟩, s8, h8, k⟩ := bind_ok_elim k
          have ⟨_, _, hLck8, hLdLeTot6, hTot8, _, _, _, hM8, _, _⟩ := p1_settleFirewallLoss_leg_firewall hL hSlotR h8
          have hSp8 : s8.stackSp = s6.stackSp := (UserSecurity.compiled_settleFirewallLoss_rel hL hSlotR h8).2
          obtain ⟨curF, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h9; subst s9
          have hTot6 : s6.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
            readU64_eq_of_span hL.pHi (by decide) (fun x hx => hM6 x (by unfold inSpanNat at hx; omega) id)
          have hLck6 : s6.readU64 (lpR + LegOff.lockedMm) = s.readU64 (lpR + LegOff.lockedMm) :=
            readU64_eq_of_span hRNW (by decide) (fun x hx => hM6 x (by unfold inSpanNat at hx; omega) id)
          have hId8 : (s8.readU64 (fData + PflOff.totalLockedMm)).toNat + (s.readU64 (lpR + LegOff.lockedMm)).toNat =
              (s.readU64 (fData + PflOff.totalLockedMm)).toNat + (s8.readU64 (lpR + LegOff.lockedMm)).toNat := by
            rw [hTot8, hLck8, hTot6, hLck6]
            have hLdLeLck : (if (loss - (if loss < pp0 then loss else pp0)) - (if (loss - (if loss < pp0 then loss else pp0)) < s6.readU64 (fData + PflOff.capital) then (loss - (if loss < pp0 then loss else pp0)) else s6.readU64 (fData + PflOff.capital)) < s6.readU64 (lpR + LegOff.lockedMm) then (loss - (if loss < pp0 then loss else pp0)) - (if (loss - (if loss < pp0 then loss else pp0)) < s6.readU64 (fData + PflOff.capital) then (loss - (if loss < pp0 then loss else pp0)) else s6.readU64 (fData + PflOff.capital)) else s6.readU64 (lpR + LegOff.lockedMm)).toNat ≤ (s.readU64 (lpR + LegOff.lockedMm)).toNat := by
              rw [← hLck6]; by_cases hc : (loss - (if loss < pp0 then loss else pp0)) - (if (loss - (if loss < pp0 then loss else pp0)) < s6.readU64 (fData + PflOff.capital) then (loss - (if loss < pp0 then loss else pp0)) else s6.readU64 (fData + PflOff.capital)) < s6.readU64 (lpR + LegOff.lockedMm)
              · simp only [hc, ↓reduceIte]; exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hc)
              · simp only [hc, ↓reduceIte]; exact Nat.le_refl _
            rw [hLck6] at hLdLeLck; rw [hTot6, hLck6] at hLdLeTot6; dsimp only [lpR] at *; omega
          have hM8R : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s8.mem x = s.mem x := fun x hx hNR =>
            (hM8 x hx (fun hd => hNR (Or.inl hd)) (fun hm => hNR (Or.inr (Or.inl hm)))
              (fun hc => hNR (Or.inr (Or.inr (Or.inl (by unfold inSpanNat at hc ⊢; rw [hCapNW] at hc; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)))))
              (fun ht => hNR (Or.inr (Or.inr (Or.inl (by unfold inSpanNat at ht ⊢; rw [hTotNW] at ht; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)))))
              (fun hl => hNR (Or.inr (Or.inr (Or.inr (by unfold inSpanNat at hl ⊢; rw [hLckNW] at hl; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)))))).trans (hM6 x hx id)
          by_cases hr : (decide (sf' > 0) || decide (curF < prevF)) = true
          · simp only [hr, ↓reduceIte] at k
            obtain ⟨_, s10, h10, k10⟩ := bind_ok_elim k; have hs10 := UserSecurity.storeU64_ok_pure h10
            have hSp10 : s10.stackSp = s8.stackSp := by rw [hs10]; rfl
            have hLrNW := u64_add_nw (a := mRData) (b := MktOff.lastRampSlot) (by have : MktOff.lastRampSlot.toNat = 152 := rfl; omega)
            have hNotM : ∀ x, ¬ inSpanNat mRData MktOff.size.toNat x → s10.mem x = s8.mem x := fun x hNM => by
              rw [hs10]; exact UserSecurity.mem_writeU64_outside_pure s8 _ x _ (by rw [hLrNW]; have : MktOff.lastRampSlot.toNat = 152 := rfl; omega)
                (fun hin => hNM (by rw [hLrNW] at hin; have : MktOff.lastRampSlot.toNat = 152 := rfl; have : MktOff.size.toNat = 416 := rfl; exact ⟨by omega, by omega⟩))
            have hTot10 : s10.readU64 (fData + PflOff.totalLockedMm) = s8.readU64 (fData + PflOff.totalLockedMm) :=
              readU64_eq_of_span hL.pHi (by decide) (fun x hx => hNotM x (hDisjM x hx))
            have hLck10 : s10.readU64 (lpR + LegOff.lockedMm) = s8.readU64 (lpR + LegOff.lockedMm) :=
              readU64_eq_of_span hRNW (by decide) (fun x hx => hNotM x (hDisjM x (by unfold inSpanNat at hx ⊢; have : PflOff.legStride.toNat = 104 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
            exact hAfterEK s10 pp' sf' (by rw [hSp10, hSp8]; omega) (by rw [hSp10, hSp8]; omega)
              (fun x hx hNR => (hNotM x (fun hm => hNR (Or.inr (Or.inl hm)))).trans (hM8R x hx hNR))
              (by rw [hTot10, hLck10]; exact hId8) k10
          · simp only [hr, Bool.false_eq_true, ↓reduceIte] at k
            exact hAfterEK s8 pp' sf' (by rw [hSp8]; omega) (by rw [hSp8]; omega) hM8R hId8 k
        · simp only [hLoss, ↓reduceIte] at k; exact hAfterEK s pp0 0 (by omega) hSpHi (fun _ _ _ => rfl) rfl k
    · simp only [hActive, Bool.false_eq_true, ↓reduceIte] at k; exact hTail s pp0 0 (by omega) hSpHi (fun _ _ _ => rfl) rfl k
  have ⟨hMAll, hIdAll⟩ := hMain
  refine ⟨fun x hx h1 h2 h3 h4 => hMAll x hx (fun hr => by rcases hr with a | b | c | d; exact h1 a; exact h2 b; exact h3 c; exact h4 d),
    hIdAll, by dsimp only [lpR] at hIdAll; omega, fun slotB hSlotB hne => ?_⟩
  have hBNW := legPtrAt_nw hL.pHi hSlotB
  have hLpBNat := legPtrAt_toNat hL.pHi hSlotB
  have hBInPfl : ∀ x, inSpanNat (Program.legPtrAt fData slotB) PflOff.legStride.toNat x → inSpanNat fData PflOff.size.toNat x := fun x hx => by
    unfold inSpanNat at hx ⊢; rw [hLpBNat] at hx; unfold legByteOff at hx
    have hS : PflOff.legStride.toNat = 104 := rfl; have hH : PflOff.headerSize.toNat = 144 := rfl; have hZ : PflOff.size.toNat = 976 := rfl; have hM : MAX_LEGS.toNat = 8 := rfl; rw [hS, hH] at hx; rw [hZ]; omega
  have hMemB : ∀ x, inSpanNat (Program.legPtrAt fData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x := fun x hx => by
    have hp := hBInPfl x hx
    exact hMAll x (by unfold inSpanNat at hp; omega) fun hr => by
      rcases hr with hd | hm | hh | hlr
      · exact hDisjD x hp hd
      · exact hDisjM x hp hm
      · exact leg_disjoint_from_hdr hL.pHi hSlotB x hx hh
      · exact leg_inSpan_disjoint hL.pHi hSlotB hSlotR hne x hx hlr
  exact ⟨hMemB, readU64_eq_of_span hBNW (by decide) hMemB, readU64_eq_of_span hBNW (by decide) hMemB,
    readU64_eq_of_span hBNW (by decide) hMemB, readU8_eq_of_span hBNW (by decide) hMemB, readU64_eq_of_span hBNW (by decide) hMemB⟩

/-! ### Section 1B: Compiled Other-Leg & Firewall Helpers (Ops 10, 11, 12, 13, 15, 17, 23) + Trace-Level P1 -/

theorem ChainLegBitIdentical.refl (c : Chain) (pKey : Pubkey) (idx : Nat) :
    ChainLegBitIdentical c c pKey idx := fun _ _ => rfl

theorem ChainLegBitIdentical.trans {c1 c2 c3 : Chain} {pKey : Pubkey} {idx : Nat}
    (h1 : ChainLegBitIdentical c1 c2 pKey idx) (h2 : ChainLegBitIdentical c2 c3 pKey idx) :
    ChainLegBitIdentical c1 c3 pKey idx := fun off hoff => (h2 off hoff).trans (h1 off hoff)

theorem ChainLegBitIdentical.of_data_eq {c c' : Chain} {pKey : Pubkey} {idx : Nat}
    (h : (c'.acctOrEmpty pKey).data = (c.acctOrEmpty pKey).data) :
    ChainLegBitIdentical c c' pKey idx := fun off _ => by rw [h]

theorem ChainLegBitIdentical.fields {c c' : Chain} {pKey : Pubkey} {idx : Nat}
    (h : ChainLegBitIdentical c c' pKey idx) :
    chainPflLegLockedMm c' pKey idx = chainPflLegLockedMm c pKey idx ∧
    chainPflLegRawPosPnl c' pKey idx = chainPflLegRawPosPnl c pKey idx ∧
    chainPflLegPosPnl c' pKey idx = chainPflLegPosPnl c pKey idx ∧
    chainPflLegRawBasis c' pKey idx = chainPflLegRawBasis c pKey idx ∧
    chainPflLegSide c' pKey idx = chainPflLegSide c pKey idx ∧
    chainPflLegEntryK c' pKey idx = chainPflLegEntryK c pKey idx ∧
    chainPflLegActive c' pKey idx = chainPflLegActive c pKey idx ∧
    chainPflLegMarket c' pKey idx = chainPflLegMarket c pKey idx := by
  have hU64 : ∀ off : Nat, off + 8 ≤ PflOff.legStride.toNat →
      byteArrayReadU64 (c'.acctOrEmpty pKey).data (legByteOff idx + off) =
      byteArrayReadU64 (c.acctOrEmpty pKey).data (legByteOff idx + off) := fun off hfit =>
    byteArrayReadU64_eq_of_range fun k hk => by rw [Nat.add_assoc]; exact h (off + k) (by omega)
  have hAct : chainPflLegActive c' pKey idx = chainPflLegActive c pKey idx := by
    unfold chainPflLegActive
    have hEq := h LegOff.active.toNat (by decide); unfold legByteOff at hEq; rw [hEq]
  have hMkt : chainPflLegMarket c' pKey idx = chainPflLegMarket c pKey idx := by
    unfold chainPflLegMarket byteArrayReadPubkey
    have h0 := hU64 LegOff.market.toNat (by decide)
    have h1 := hU64 (LegOff.market.toNat + 8) (by decide)
    have h2 := hU64 (LegOff.market.toNat + 16) (by decide)
    have h3 := hU64 (LegOff.market.toNat + 24) (by decide)
    unfold legByteOff at h0 h1 h2 h3
    simp only [← Nat.add_assoc] at h0 h1 h2 h3 ⊢; rw [h0, h1, h2, h3]
  refine ⟨congrArg UInt64.toNat (hU64 LegOff.lockedMm.toNat (by decide)),
    congrArg UInt64.toNat (hU64 LegOff.posPnl.toNat (by decide)), ?_,
    congrArg UInt64.toNat (hU64 LegOff.rawBasis.toNat (by decide)),
    h LegOff.side.toNat (by decide),
    congrArg UInt64.toNat (hU64 LegOff.entryK.toNat (by decide)), hAct, hMkt⟩
  unfold chainPflLegPosPnl; rw [hAct]; split
  · have hP := hU64 LegOff.posPnl.toNat (by decide); unfold legByteOff at hP; exact congrArg UInt64.toNat hP
  · rfl

private theorem findEmptySlotLoop_active_eq_zero (pflData : Ptr) :
    ∀ (n : Nat) (idx r : UInt64) (s s' : SvmState),
      (MAX_LEGS - idx).toNat = n →
      Program.findEmptySlotLoop pflData idx s = .ok r s' →
      s' = s ∧ (r.toNat < MAX_LEGS.toNat → s.readU8 (Program.legPtrAt pflData r + LegOff.active) = 0) := by
  intro n
  induction n with
  | zero =>
    intro idx r s s' hn h
    unfold Program.findEmptySlotLoop at h
    have hGe : idx ≥ MAX_LEGS := by
      by_cases hlt : idx < MAX_LEGS
      · have hltN : idx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp hlt
        have hSub := u64_sub_nw (Nat.le_of_lt hltN); omega
      · exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h))
    simp only [hGe] at h; cases h
    exact ⟨rfl, fun hlt => absurd hlt (by decide)⟩
  | succ k ih =>
    intro idx r s s' hn h
    unfold Program.findEmptySlotLoop at h
    by_cases hGe : idx ≥ MAX_LEGS
    · simp only [hGe] at h; cases h; exact ⟨rfl, fun hlt => absurd hlt (by decide)⟩
    · simp only [hGe] at h
      have hLtN : idx.toNat < MAX_LEGS.toNat := Nat.lt_of_not_ge (fun hg => hGe (UInt64.le_iff_toNat_le.mpr hg))
      obtain ⟨act, s1, h1, k1⟩ := bind_ok_elim h; have ⟨hAct, _⟩ := UserSecurity.loadU8_ok_pure h1; subst s1
      by_cases h0 : (act == 0) = true
      · simp only [h0, ↓reduceIte] at k1; cases k1
        exact ⟨rfl, fun _ => hAct.symm.trans (beq_iff_eq.mp h0)⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at k1
        have hM8 : MAX_LEGS.toNat = 8 := rfl
        have hAdd1 : (idx + 1).toNat = idx.toNat + 1 := u64_add_nw (by have : (1 : UInt64).toNat = 1 := rfl; omega)
        have hSub1 : (MAX_LEGS - (idx + 1)).toNat = k := by
          rw [u64_sub_nw (by omega), hAdd1]; rw [u64_sub_nw (Nat.le_of_lt hLtN)] at hn; omega
        exact ih (idx + 1) r s s' hSub1 k1

def inPflHdr4 (fData x : UInt64) : Prop :=
  fData.toNat + 4 ≤ x.toNat ∧ x.toNat < fData.toNat + PflOff.headerSize.toNat

private theorem cfs_storeU8_hdr4 {R : UInt64 → Prop} {base off : Ptr} {v : UInt8}
    (hNW : base.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hFit : 4 ≤ off.toNat ∧ off.toNat < PflOff.headerSize.toNat)
    (hR : ∀ x, inPflHdr4 base x → R x) : CpiFreeSpec R 0 (storeU8 base off v) :=
  cfs_rawStoreU8 (base + off) v fun _ => hR _ ⟨by rw [u64_add_nw (by omega)]; omega, by rw [u64_add_nw (by omega)]; omega⟩

private theorem cfs_storeU64_hdr4 {R : UInt64 → Prop} {base off v : Ptr}
    (hNW : base.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hFit : 4 ≤ off.toNat ∧ off.toNat + 8 ≤ PflOff.headerSize.toNat)
    (hR : ∀ x, inPflHdr4 base x → R x) : CpiFreeSpec R 0 (storeU64 base off v) :=
  cfs_rawStoreU64 (base + off) v (by rw [u64_add_nw (by omega)]; omega) fun x _ hx =>
    hR x ⟨by unfold inSpanNat at hx; rw [u64_add_nw (by omega)] at hx; omega,
          by unfold inSpanNat at hx; rw [u64_add_nw (by omega)] at hx; omega⟩

private theorem cfs_addU64At_hdr4 {R : UInt64 → Prop} {base off delta : Ptr}
    (hNW : base.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hFit : 4 ≤ off.toNat ∧ off.toNat + 8 ≤ PflOff.headerSize.toNat)
    (hR : ∀ x, inPflHdr4 base x → R x) : CpiFreeSpec R 0 (Program.addU64At base off delta) := by
  unfold Program.addU64At
  exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_storeU64_hdr4 hNW hFit hR

private theorem cfs_subU64At_hdr4 {R : UInt64 → Prop} {base off delta : Ptr}
    (hNW : base.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hFit : 4 ≤ off.toNat ∧ off.toNat + 8 ≤ PflOff.headerSize.toNat)
    (hR : ∀ x, inPflHdr4 base x → R x) : CpiFreeSpec R 0 (Program.subU64At base off delta) := by
  unfold Program.subU64At
  exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ => cfs_storeU64_hdr4 hNW hFit hR

private theorem findOrAllocLegSlot_other_leg
    {pflData mktKey mid slotR slotB : UInt64} {s s' : SvmState}
    (hPNW : pflData.toNat + PflOff.size.toNat < 2 ^ 64)
    (_hSlotB : slotB.toNat < MAX_LEGS.toNat)
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hActB : s.readU8 (Program.legPtrAt pflData slotB + LegOff.active) ≠ 0)
    (hMktNe : LeanSVM.Verify.readPubkey s (Program.legPtrAt pflData slotB + LegOff.market) ≠
              LeanSVM.Verify.readPubkey s mktKey)
    (hCall : Program.findOrAllocLegSlot pflData mktKey mid s = .ok slotR s') :
    slotR.toNat < MAX_LEGS.toNat ∧ slotR ≠ slotB ∧ s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inPflHdr4 pflData x →
      ¬ inSpanNat (Program.legPtrAt pflData slotR) PflOff.legStride.toNat x → s'.mem x = s.mem x) := by
  unfold Program.findOrAllocLegSlot at hCall
  obtain ⟨existing, s1, h1, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h1; subst s1
  by_cases hEx : existing < MAX_LEGS
  · simp only [hEx, ↓reduceIte] at k
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k
    obtain ⟨hs2, hMkEqU⟩ := UserSecurity.requireKeyEq_ok_pure h2; subst s2
    have hMkEq : LeanSVM.Verify.readPubkey s mktKey = LeanSVM.Verify.readPubkey s (Program.legPtrAt pflData existing + LegOff.market) := by
      unfold UserSecurity.readPubkey at hMkEqU; unfold LeanSVM.Verify.readPubkey
      injection hMkEqU with w0 w1 w2 w3; rw [w0, w1, w2, w3]
    cases k2
    have hNe : slotR ≠ slotB := fun heq => hMktNe (by rw [← heq]; exact hMkEq.symm)
    exact ⟨UInt64.lt_iff_toNat_lt.mp hEx, hNe, rfl, fun _ _ _ _ => rfl⟩
  · simp only [hEx, ↓reduceIte] at k
    obtain ⟨cnt, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
    obtain ⟨empty, s3, h3, k⟩ := bind_ok_elim k
    have ⟨hS3, hAct0⟩ := findEmptySlotLoop_active_eq_zero pflData _ 0 empty s s3 rfl h3; subst s3
    obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨hEmpB, _⟩ := UserSecurity.require_ok_elim h4; subst s4
    have hEmpLt : empty.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmpB)
    have hNe : empty ≠ slotB := fun heq => hActB (by rw [← heq]; exact hAct0 hEmpLt)
    let lp := Program.legPtrAt pflData empty
    have hENW := legPtrAt_nw hPNW hEmpLt
    have hHNW : pflData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    let R : UInt64 → Prop := fun x => inPflHdr4 pflData x ∨ inSpanNat lp PflOff.legStride.toNat x
    have hCfs : CpiFreeSpec R 0 (do
        storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.marketId mid
        pubkeyCopy (lp + LegOff.market) mktKey; storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
        storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0; storeU64 lp LegOff.cachedIm 0
        storeU64 lp LegOff.lastRefreshSlot 0; storeU64 lp LegOff.lockedMm 0
        storeU8 pflData PflOff.legCount (cnt + 1); pure empty) := by
      have hLR : ∀ x, inSpanNat lp PflOff.legStride.toNat x → R x := fun _ hx => Or.inr hx
      have hHR : ∀ x, inPflHdr4 pflData x → R x := fun _ hx => Or.inl hx
      apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_pubkeyCopy_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hENW) (by decide) hLR); intro _
      apply cfs_bind0 (cfs_storeU8_hdr4 hHNW (by decide) hHR); intro _
      exact cfs_pure empty
    have ⟨_, _, hSpLe, hSpDr, hM⟩ := hCfs.2 s slotR s' (Nat.zero_le _) hSpHi k
    have hSlotEq : slotR = empty := by
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k
      obtain ⟨_, _, _, k⟩ := bind_ok_elim k; obtain ⟨_, _, _, k⟩ := bind_ok_elim k; cases k; rfl
    subst hSlotEq
    exact ⟨hEmpLt, hNe, UInt64.toNat_inj.mp (by omega), fun x hx hNH hNL => hM x hx (fun hr => hr.elim hNH hNL)⟩

private theorem freeLegIfEmpty_firewall {fData slotR : Ptr} {s s' : SvmState}
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hCall : Program.freeLegIfEmpty fData slotR s = .ok () s') :
    let lpR := Program.legPtrAt fData slotR
    s'.stackSp = s.stackSp ∧
    (∀ x : UInt64, ¬ inSpanNat fData PflOff.headerSize.toNat x →
      ¬ inSpanNat lpR PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
    s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) ∧
    s'.readU64 (lpR + LegOff.lockedMm) = s.readU64 (lpR + LegOff.lockedMm) := by
  let lpR := Program.legPtrAt fData slotR
  have hp976 : fData.toNat + 976 < 2 ^ 64 := hPNW
  have hRNW := legPtrAt_nw hPNW hSlotR
  have hr104 : lpR.toNat + 104 < 2 ^ 64 := hRNW
  have hTotNW := u64_add_nw (a := fData) (b := PflOff.totalLockedMm) (by have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)
  have hLckNW := u64_add_nw (a := lpR) (b := LegOff.lockedMm) (by have : LegOff.lockedMm.toNat = 96 := rfl; omega)
  have hLCNW := u64_add_nw (a := fData) (b := PflOff.legCount) (by have : PflOff.legCount.toNat = 4 := rfl; omega)
  unfold Program.freeLegIfEmpty at hCall
  obtain ⟨act, s1, h1, k⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h1; subst s1
  by_cases hA : (act != 0) = true
  · simp only [hA, ↓reduceIte] at k
    obtain ⟨side, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
    obtain ⟨rawB, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
    obtain ⟨pnl, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
    obtain ⟨lock, s5, h5, k⟩ := bind_ok_elim k; have ⟨hLkEq, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
    by_cases hE : (side == SIDE_FLAT && rawB == 0 && pnl == 0 && lock == 0) = true
    · simp only [hE, ↓reduceIte] at k
      have hLock0 : lock = 0 := by rcases Bool.and_eq_true _ _ |>.mp hE with ⟨_, h4⟩; exact beq_iff_eq.mp h4
      obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k
      have hWords : (PflOff.legStride >>> 3).toNat * 8 = 104 := by decide
      have hZ := UserSecurity.zeroWordsLoop_ok_pure (by have : (0 : UInt64).toNat = 0 := rfl; rw [hWords]; dsimp only [lpR] at hr104; omega) h6
      obtain ⟨cnt, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h7; subst s7
      have hs' := UserSecurity.storeU8_ok_pure k
      have hSp6 : s6.stackSp = s.stackSp := hZ.1
      have hOut6 : ∀ x, ¬ inSpanNat lpR PflOff.legStride.toNat x → s6.mem x = s.mem x := fun x hNL =>
        hZ.2.2.2.1 x (fun hin => hNL (by unfold inSpanNat; have : (0 : UInt64).toNat = 0 := rfl; have : PflOff.legStride.toNat = 104 := rfl; rw [hWords] at hin; dsimp only [lpR]; exact ⟨by omega, by omega⟩))
      have hMemS' : ∀ x, ¬ inSpanNat fData PflOff.headerSize.toNat x → ¬ inSpanNat lpR PflOff.legStride.toNat x → s'.mem x = s.mem x := fun x hNH hNL => by
        rw [hs', UserSecurity.mem_writeU8_other s6 _ x _ (fun heq => hNH (by rw [heq]; unfold inSpanNat; rw [hLCNW]; have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; exact ⟨by omega, by omega⟩))]
        exact hOut6 x hNL
      have hTotS' : s'.readU64 (fData + PflOff.totalLockedMm) = s.readU64 (fData + PflOff.totalLockedMm) :=
        readU64_eq_of_memEqRange (by rw [hTotNW]; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega) fun x hx => by
          rw [hs', UserSecurity.mem_writeU8_other s6 _ x _ (fun heq => by unfold inSpan at hx; rw [heq, hLCNW, hTotNW] at hx; have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.totalLockedMm.toNat = 16 := rfl; omega)]
          exact hOut6 x (fun hl => leg_disjoint_from_hdr hPNW hSlotR x hl (by unfold inSpan at hx; unfold inSpanNat; rw [hTotNW] at hx; have : PflOff.totalLockedMm.toNat = 16 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; have : (8 : UInt64).toNat = 8 := rfl; exact ⟨by omega, by omega⟩))
      have hLckS' : s'.readU64 (lpR + LegOff.lockedMm) = s.readU64 (lpR + LegOff.lockedMm) := by
        rw [← hLkEq, hLock0]
        have hZByte : ∀ k : Nat, k < 8 → s'.mem (lpR + LegOff.lockedMm + UInt64.ofNat k) = 0 := fun k hk => by
          have hAddr := u64_add_nw (a := lpR + LegOff.lockedMm) (b := UInt64.ofNat k) (by rw [hLckNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have : LegOff.lockedMm.toNat = 96 := rfl; omega)
          have hInL : inSpanNat lpR PflOff.legStride.toNat (lpR + LegOff.lockedMm + UInt64.ofNat k) := by
            unfold inSpanNat; rw [hAddr, hLckNW, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have : LegOff.lockedMm.toNat = 96 := rfl; have : PflOff.legStride.toNat = 104 := rfl; exact ⟨by omega, by omega⟩
          rw [hs', UserSecurity.mem_writeU8_other s6 _ _ _ (fun heq => leg_disjoint_from_hdr hPNW hSlotR _ hInL (by rw [heq]; unfold inSpanNat; rw [hLCNW]; have : PflOff.legCount.toNat = 4 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; exact ⟨by omega, by omega⟩))]
          exact hZ.2.2.2.2 _ (by rw [hAddr, hLckNW]; have : (0 : UInt64).toNat = 0 := rfl; dsimp only [lpR]; omega)
            (by rw [hAddr, hLckNW, hWords, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; have : (0 : UInt64).toNat = 0 := rfl; have : LegOff.lockedMm.toNat = 96 := rfl; dsimp only [lpR]; omega)
        unfold SvmState.readU64 SvmState.readU32
        have hb0 : s'.mem (lpR + LegOff.lockedMm) = 0 := by have h0 := hZByte 0 (by omega); rwa [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h0
        have hb1 : s'.mem (lpR + LegOff.lockedMm + 1) = 0 := hZByte 1 (by omega)
        have hb2 : s'.mem (lpR + LegOff.lockedMm + 2) = 0 := hZByte 2 (by omega)
        have hb3 : s'.mem (lpR + LegOff.lockedMm + 3) = 0 := hZByte 3 (by omega)
        have hb4 : s'.mem (lpR + LegOff.lockedMm + 4) = 0 := hZByte 4 (by omega)
        have hb5 := hZByte 5 (by omega); have hb6 := hZByte 6 (by omega); have hb7 := hZByte 7 (by omega)
        have hEq4 : ∀ k : Nat, lpR + LegOff.lockedMm + 4 + UInt64.ofNat k = lpR + LegOff.lockedMm + UInt64.ofNat (4 + k) := fun k => by
          apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp [UInt64.toNat_ofNat']; omega
        have h4 : lpR + LegOff.lockedMm + 4 + 1 = lpR + LegOff.lockedMm + UInt64.ofNat 5 := hEq4 1
        have h5' : lpR + LegOff.lockedMm + 4 + 2 = lpR + LegOff.lockedMm + UInt64.ofNat 6 := hEq4 2
        have h6' : lpR + LegOff.lockedMm + 4 + 3 = lpR + LegOff.lockedMm + UInt64.ofNat 7 := hEq4 3
        rw [h4, h5', h6', hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; decide
      exact ⟨by rw [hs']; exact hSp6, hMemS', hTotS', hLckS'⟩
    · simp only [hE, Bool.false_eq_true, ↓reduceIte] at k; cases k; exact ⟨rfl, fun _ _ _ => rfl, rfl, rfl⟩
  · simp only [hA, Bool.false_eq_true, ↓reduceIte] at k; cases k; exact ⟨rfl, fun _ _ _ => rfl, rfl, rfl⟩

private theorem cfs_applyExecSpread_hdr {R : UInt64 → Prop} {mData fBuyer fSeller qty execPrice : Ptr} (clamp : Bool)
    (hBNW : fBuyer.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hSNW : fSeller.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64)
    (hB : ∀ x, inPflHdr4 fBuyer x → R x)
    (hS : ∀ x, inPflHdr4 fSeller x → R x) :
    CpiFreeSpec R 16 (Program.applyExecSpread mData fBuyer fSeller qty execPrice clamp) := by
  unfold Program.applyExecSpread
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 16) (by omega) (cfs_pure ())
  intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro markP
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 16) (by omega) (cfs_pure ())
  intro _; apply cfs_have
  have hTail : CpiFreeSpec R 8 (do
      let spread ← Math.mulDiv64Ceil qty (if execPrice > markP then execPrice - markP else markP - execPrice) POS_SCALE
      if spread > 0 then
        if execPrice > markP then do
          let cL ← loadU64 fBuyer PflOff.capital; SolanaM.require (cL >= spread) PErr.insufficientFunds
          storeU64 fBuyer PflOff.capital (cL - spread); Program.addU64At fSeller PflOff.capital spread
        else do
          let cS ← loadU64 fSeller PflOff.capital; SolanaM.require (cS >= spread) PErr.insufficientFunds
          storeU64 fSeller PflOff.capital (cS - spread); Program.addU64At fBuyer PflOff.capital spread) := by
    apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _
    apply cfs_ite
    · intro _; apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
        apply cfs_bind0 (cfs_storeU64_hdr4 hBNW (by decide) hB); intro _
        exact cfs_addU64At_hdr4 hSNW (by decide) hS
      · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
        apply cfs_bind0 (cfs_storeU64_hdr4 hSNW (by decide) hS); intro _
        exact cfs_addU64At_hdr4 hBNW (by decide) hB
    · intro _; exact cfs_pure ()
  apply cfs_ite
  · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 8) (by omega) (cfs_mulDiv64 _ _ _); intro _
    apply cfs_bind0 (cfs_require _ _); intro _; exact hTail
  · intro _; exact cfs_le (d1 := 8) (d2 := 16) (by omega) hTail

private theorem cfs_creditTradeFee_dm {R : UInt64 → Prop} {dData mData fee : Ptr}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x) (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x) :
    CpiFreeSpec R 8 (Program.creditTradeFee dData mData fee) := by
  unfold Program.creditTradeFee
  apply cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_have
  have hBody : ∀ rewFee : UInt64, CpiFreeSpec R 0 (
      have remFee := fee - rewFee
      have __do_jp := fun (_ : PUnit) =>
        if rewFee > 0 then do
          Program.addU64At mData MktOff.rewardAccrued rewFee
          Program.addU64At dData DexOff.totalRewards rewFee
        else pure ()
      if remFee > 0 then do
        let fc ← loadU64 mData MktOff.fundingCfg
        if (fc != 0) = true then do
          let r ← Program.addU64At dData DexOff.totalSurplus remFee; __do_jp r
        else do
          Program.addU64At mData MktOff.insurance remFee
          let r ← Program.addU64At dData DexOff.totalInsurance remFee; __do_jp r
      else __do_jp ()) := fun rewFee => by
    apply cfs_have; apply cfs_have
    have hRew : CpiFreeSpec R 0 (if rewFee > 0 then do
        Program.addU64At mData MktOff.rewardAccrued rewFee
        Program.addU64At dData DexOff.totalRewards rewFee else pure ()) := by
      apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM); intro _
        exact cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD
      · intro _; exact cfs_pure ()
    apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
      apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD); intro _; exact hRew
      · intro _; apply cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD); intro _; exact hRew
    · intro _; exact hRew
  apply cfs_ite
  · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_bind0 (cfs_pure 0) hBody)
  · intro _; exact cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _) hBody

private theorem cfs_updatePremiumEwma_m {R : UInt64 → Prop} {mData qty execP markP maxOi fee : Ptr}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64) (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x) :
    CpiFreeSpec R 24 (Program.updatePremiumEwma mData qty execP markP maxOi fee) := by
  unfold Program.updatePremiumEwma
  apply cfs_ite
  · intro _; exact cfs_le (by omega) (cfs_pure ())
  · intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_ite
    · intro _; exact cfs_le (by omega) (cfs_pure ())
    · intro _; apply cfs_have; apply cfs_have
      apply cfs_bind_le (d1 := 8) (d2 := 16) (by omega) (cfs_mulDiv64 _ _ _); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have; apply cfs_have
      apply cfs_bind_le (d1 := 8) (d2 := 8) (by omega) (cfs_mulDiv64 _ _ _); intro _; apply cfs_have
      apply cfs_ite
      · intro _; exact cfs_le (by omega) (cfs_pure ())
      · intro _
        apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
        apply cfs_ite
        · intro _; apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _); intro _
          apply cfs_bind0 (cfs_pure _); intro _; exact cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM
        · intro _; apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64 _ _ _); intro _
          apply cfs_bind0 (cfs_pure _); intro _; exact cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM

theorem cfs_freeLegIfEmpty_hdr_leg {R : UInt64 → Prop} {fData slotR : Ptr}
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotR) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 0 (Program.freeLegIfEmpty fData slotR) := by
  have hHNW : fData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hRNW := legPtrAt_nw hPNW hSlotR
  unfold Program.freeLegIfEmpty; apply cfs_have
  apply cfs_bind0 (cfs_loadU8 _ _); intro _; apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_loadU8 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_ite
    · intro _
      apply cfs_bind0 (cfs_zeroWordsLoop_in (sz := PflOff.legStride.toNat) hRNW hL 13 0 13 rfl (by decide)); intro _
      apply cfs_bind0 (cfs_loadU8 _ _); intro _; apply cfs_have
      exact cfs_storeU8_hdr4 hHNW (by decide) hH
    · intro _; exact cfs_pure ()
  · intro _; exact cfs_pure ()

theorem cfs_syncLegMargins_hdr_leg {R : UInt64 → Prop} {mData fData slotR curSlot : Ptr}
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotR) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 40 (Program.syncLegMargins mData fData slotR curSlot) := by
  have hHNW : fData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hRNW := legPtrAt_nw hPNW hSlotR
  unfold Program.syncLegMargins; apply cfs_have
  apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind_le (d1 := 8) (d2 := 32) (by omega) (cfs_legEffectiveQty _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind_le (d1 := 16) (d2 := 16) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind_le (d1 := 16) (d2 := 0) (by omega) (cfs_computeMarginWithFloor _ _ _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_have; apply cfs_have
  apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _; apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
  apply cfs_bind0 (cfs_storeU64_hdr4 hHNW (by decide) hH); intro _
  apply cfs_bind0 (cfs_storeU64_hdr4 hHNW (by decide) hH); intro _
  apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
  apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
  apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
  apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
  apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite
  · intro _; apply cfs_have
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
    apply cfs_bind0 (cfs_subU64At_hdr4 hHNW (by decide) hH); intro _
    exact cfs_addU64At_hdr4 hHNW (by decide) hH
  · intro _; apply cfs_ite
    · intro _; apply cfs_have; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
      apply cfs_ite
      · intro _
        apply cfs_bind0 (cfs_storeU64_hdr4 hHNW (by decide) hH); intro _
        apply cfs_bind0 (cfs_addU64At_hdr4 hHNW (by decide) hH); intro _
        exact cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL
      · intro _; exact cfs_pure ()
    · intro _; exact cfs_pure ()

private theorem cfs_settleFirewallLoss_hdr_leg {R : UInt64 → Prop} {dData mData fData slotR posPnl loss : Ptr} (allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotR) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 0 (Program.settleFirewallLoss dData mData fData (Program.legPtrAt fData slotR) posPnl loss allowBankrupt) := by
  have hHNW : fData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hRNW := legPtrAt_nw hPNW hSlotR
  have hM352 : mData.toNat + 352 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
  have hM352R : ∀ x, inSpanNat mData 352 x → R x := fun x hx => hM x ⟨hx.1, by have := hx.2; have : MktOff.size.toNat = 416 := rfl; omega⟩
  unfold Program.settleFirewallLoss
  apply cfs_have; apply cfs_have
  have hAfter1 : CpiFreeSpec R 0 (do
      let rem1 := loss - if loss < posPnl then loss else posPnl
      let freeCap ← loadU64 fData PflOff.capital
      let freeDeb := if rem1 < freeCap then rem1 else freeCap
      if freeDeb > 0 then storeU64 fData PflOff.capital (freeCap - freeDeb)
      let rem2 := rem1 - freeDeb
      let legLock ← loadU64 (Program.legPtrAt fData slotR) LegOff.lockedMm
      let lockDeb := if rem2 < legLock then rem2 else legLock
      if lockDeb > 0 then do
        storeU64 (Program.legPtrAt fData slotR) LegOff.lockedMm (legLock - lockDeb)
        Program.subU64At fData PflOff.totalLockedMm lockDeb
      let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
      let capDeb := freeDeb + lockDeb
      if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
      pure (posPnl - if loss < posPnl then loss else posPnl, sf)) := by
    apply cfs_have; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
    have hAfter2 : ∀ freeDeb : UInt64, CpiFreeSpec R 0 (do
        let rem2 := (loss - if loss < posPnl then loss else posPnl) - freeDeb
        let legLock ← loadU64 (Program.legPtrAt fData slotR) LegOff.lockedMm
        let lockDeb := if rem2 < legLock then rem2 else legLock
        if lockDeb > 0 then do
          storeU64 (Program.legPtrAt fData slotR) LegOff.lockedMm (legLock - lockDeb)
          Program.subU64At fData PflOff.totalLockedMm lockDeb
        let sf ← Program.writeOffShortfall mData (rem2 - lockDeb) allowBankrupt
        let capDeb := freeDeb + lockDeb
        if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
        pure (posPnl - if loss < posPnl then loss else posPnl, sf)) := fun freeDeb => by
      apply cfs_have; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
      have hAfter3 : ∀ lockDeb : UInt64, CpiFreeSpec R 0 (do
          let sf ← Program.writeOffShortfall mData (((loss - if loss < posPnl then loss else posPnl) - freeDeb) - lockDeb) allowBankrupt
          let capDeb := freeDeb + lockDeb
          if capDeb > 0 then do Program.subU64At dData DexOff.totalCapital capDeb; Program.creditMarketFromLoser dData mData capDeb
          pure (posPnl - if loss < posPnl then loss else posPnl, sf)) := fun lockDeb => by
        apply cfs_bind0 (cfs_writeOffShortfall_in allowBankrupt hM352 hM352R); intro sf; apply cfs_have
        apply cfs_have; apply cfs_ite
        · intro _; apply cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD); intro _
          apply cfs_bind0 (cfs_creditMarketFromLoser_in hDNW hM352 hD hM352R); intro _; exact cfs_pure _
        · intro _; exact cfs_pure _
      apply cfs_have; apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
        apply cfs_bind0 (cfs_subU64At_hdr4 hHNW (by decide) hH); intro _; exact hAfter3 _
      · intro _; exact hAfter3 _
    apply cfs_have; apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_storeU64_hdr4 hHNW (by decide) hH); intro _; exact hAfter2 _
    · intro _; exact hAfter2 _
  apply cfs_have; apply cfs_ite
  · intro _; apply cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM); intro _; exact hAfter1
  · intro _; exact hAfter1

private theorem cfs_settleAndRefreshLeg_hdr_leg {R : UInt64 → Prop} {dData mData fData slotR curSlot : Ptr} (forceHaircut allowBankrupt : Bool)
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotR) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 56 (Program.settleAndRefreshLeg dData mData fData slotR curSlot forceHaircut allowBankrupt) := by
  have hp976 : fData.toNat + 976 < 2 ^ 64 := hPNW
  have hRNW := legPtrAt_nw hPNW hSlotR
  have hCapNW := u64_add_nw (a := fData) (b := PflOff.capital) (by have : PflOff.capital.toNat = 88 := rfl; omega)
  have hM352 : mData.toNat + 352 ≤ 2 ^ 64 := by have : MktOff.size.toNat = 416 := rfl; omega
  have hM352R : ∀ x, inSpanNat mData 352 x → R x := fun x hx => hM x ⟨hx.1, by have := hx.2; have : MktOff.size.toNat = 416 := rfl; omega⟩
  have hCapR : ∀ x, inSpanNat (fData + PflOff.capital) 8 x → R x := fun x hx =>
    hH x (by unfold inSpanNat at hx; unfold inPflHdr4; rw [hCapNW] at hx; have : PflOff.capital.toNat = 88 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega)
  have hTail : ∀ ppA sfA : UInt64, CpiFreeSpec R 48 (do
      let ppB ← Program.realizeWinnerPnl dData mData fData ppA curSlot forceHaircut
      storeU64 (Program.legPtrAt fData slotR) LegOff.posPnl ppB
      Program.syncLegMargins mData fData slotR curSlot; pure sfA) := fun ppA sfA => by
    apply cfs_bind_le (d1 := 8) (d2 := 40) (by omega) (cfs_realizeWinnerPnl_cap_only forceHaircut hDNW hM352 (by rw [hCapNW]; have : PflOff.capital.toNat = 88 := rfl; omega) hD hM352R hCapR); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
    apply cfs_bind_le (d1 := 40) (d2 := 0) (by omega) (cfs_syncLegMargins_hdr_leg hPNW hSlotR hH hL); intro _
    exact cfs_pure sfA
  unfold Program.settleAndRefreshLeg; apply cfs_have
  apply cfs_bind0 (cfs_loadU8 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_have; apply cfs_ite
  · intro _
    apply cfs_bind0 (cfs_loadU64 _ _); intro kSide; apply cfs_bind0 (cfs_loadU64 _ _); intro _
    apply cfs_have
    have hAfterEK : ∀ pp6 sf6 : UInt64, CpiFreeSpec R 48 (do
        storeU64 (Program.legPtrAt fData slotR) LegOff.entryK kSide
        let ppB ← Program.realizeWinnerPnl dData mData fData pp6 curSlot forceHaircut
        storeU64 (Program.legPtrAt fData slotR) LegOff.posPnl ppB
        Program.syncLegMargins mData fData slotR curSlot; pure sf6) := fun pp6 sf6 => by
      apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hRNW) (by decide) hL); intro _
      exact hTail pp6 sf6
    apply cfs_ite
    · intro _; apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64Sat _ _ _); intro _
      apply cfs_bind0 (cfs_creditSatGain_in hM352 hM352R); intro _; exact hAfterEK _ 0
    · intro _; apply cfs_ite
      · intro _; apply cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64CeilSat _ _ _); intro _
        apply cfs_bind0 (cfs_loadU64 _ _); intro _
        apply cfs_bind0 (cfs_settleFirewallLoss_hdr_leg allowBankrupt hDNW hMNW hPNW hSlotR hD hM hH hL); intro p
        apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_have
        apply cfs_ite
        · intro _; apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM); intro _; exact hAfterEK p.1 p.2
        · intro _; exact hAfterEK p.1 p.2
      · intro _; exact cfs_le (d1 := 48) (d2 := 56) (by omega) (hAfterEK _ 0)
  · intro _; exact cfs_le (d1 := 48) (d2 := 56) (by omega) (hTail _ 0)

private def RTrade (dData mData fLData fSData : Ptr) (slotL slotS : UInt64) (x : UInt64) : Prop :=
  inSpanNat dData DexOff.size.toNat x ∨
  inSpanNat mData MktOff.size.toNat x ∨
  inPflHdr4 fLData x ∨
  inPflHdr4 fSData x ∨
  inSpanNat (Program.legPtrAt fLData slotL) PflOff.legStride.toNat x ∨
  inSpanNat (Program.legPtrAt fSData slotS) PflOff.legStride.toNat x

private theorem not_in_RTrade_of_other_leg {dData mData fLData fSData pData slotL slotS slotB : Ptr}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSL : slotL.toNat < MAX_LEGS.toNat) (hSS : slotS.toNat < MAX_LEGS.toNat) (hSB : slotB.toNat < MAX_LEGS.toNat)
    (hCase : (pData = fLData ∧ slotL ≠ slotB) ∨ (pData = fSData ∧ slotS ≠ slotB)) :
    ∀ x : UInt64, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ RTrade dData mData fLData fSData slotL slotS x := by
  have hDisj : ∀ {a b : Ptr} {sa sb : UInt64}, UserSecurity.spansDisjoint a sa b sb →
      ∀ x, inSpanNat a sa.toNat x → ¬ inSpanNat b sb.toNat x := fun hD x ha hb => by
    unfold UserSecurity.spansDisjoint at hD; unfold inSpanNat at ha hb; rcases hD with d | d <;> omega
  have hLegInPfl : ∀ {f : Ptr} {sl : UInt64}, f.toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
      ∀ x, inSpanNat (Program.legPtrAt f sl) PflOff.legStride.toNat x → inSpanNat f PflOff.size.toNat x := fun hf hsl x hx => by
    have hN := legPtrAt_toNat hf hsl; unfold inSpanNat at hx ⊢; rw [hN] at hx; unfold legByteOff at hx
    rw [show PflOff.legStride.toNat = 104 from rfl] at hx
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  have hHdrInPfl : ∀ {f : Ptr}, ∀ x, inPflHdr4 f x → inSpanNat f PflOff.size.toNat x := fun x hx => by
    unfold inPflHdr4 at hx; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  intro x hx
  rcases hCase with ⟨hEq, hne⟩ | ⟨hEq, hne⟩
  · subst hEq
    have hp := hLegInPfl hL.l1.pHi hSB x hx
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hp; have := UInt64.le_iff_toNat_le.mp hL.l1.pLo; change ACC_MEM_LO.toNat ≤ _ at this; omega
    refine ⟨hLo, fun hr => ?_⟩
    rcases hr with hd | hm | hhl | hhs | hll | hls
    · exact hDisj hL.l1.dp x hd hp
    · exact hDisj hL.l1.mp x hm hp
    · exact leg_disjoint_from_hdr hL.l1.pHi hSB x hx ⟨by unfold inPflHdr4 at hhl; omega, hhl.2⟩
    · exact hDisj hL.p12 x hp (hHdrInPfl x hhs)
    · exact leg_inSpan_disjoint hL.l1.pHi hSB hSL hne.symm x hx hll
    · exact hDisj hL.p12 x hp (hLegInPfl hL.l2.pHi hSS x hls)
  · subst hEq
    have hp := hLegInPfl hL.l2.pHi hSB x hx
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hp; have := UInt64.le_iff_toNat_le.mp hL.l2.pLo; change ACC_MEM_LO.toNat ≤ _ at this; omega
    refine ⟨hLo, fun hr => ?_⟩
    rcases hr with hd | hm | hhl | hhs | hll | hls
    · exact hDisj hL.l2.dp x hd hp
    · exact hDisj hL.l2.mp x hm hp
    · exact hDisj hL.p12 x (hHdrInPfl x hhl) hp
    · exact leg_disjoint_from_hdr hL.l2.pHi hSB x hx ⟨by unfold inPflHdr4 at hhs; omega, hhs.2⟩
    · exact hDisj hL.p12 x (hLegInPfl hL.l1.pHi hSL x hll) hp
    · exact leg_inSpan_disjoint hL.l2.pHi hSB hSS hne.symm x hx hls

private theorem not_in_RTrade_of_magic {dData mData fLData fSData pData slotL slotS : Ptr}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSL : slotL.toNat < MAX_LEGS.toNat) (hSS : slotS.toNat < MAX_LEGS.toNat)
    (hP : pData = fLData ∨ pData = fSData) :
    ∀ x : UInt64, inSpanNat pData 4 x →
      ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ RTrade dData mData fLData fSData slotL slotS x := by
  have hDisj : ∀ {a b : Ptr} {sa sb : UInt64}, UserSecurity.spansDisjoint a sa b sb →
      ∀ x, inSpanNat a sa.toNat x → ¬ inSpanNat b sb.toNat x := fun hD x ha hb => by
    unfold UserSecurity.spansDisjoint at hD; unfold inSpanNat at ha hb; rcases hD with d | d <;> omega
  have hLegInPfl : ∀ {f : Ptr} {sl : UInt64}, f.toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
      ∀ x, inSpanNat (Program.legPtrAt f sl) PflOff.legStride.toNat x → inSpanNat f PflOff.size.toNat x := fun hf hsl x hx => by
    have hN := legPtrAt_toNat hf hsl; unfold inSpanNat at hx ⊢; rw [hN] at hx; unfold legByteOff at hx
    rw [show PflOff.legStride.toNat = 104 from rfl] at hx
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  have hHdrInPfl : ∀ {f : Ptr}, ∀ x, inPflHdr4 f x → inSpanNat f PflOff.size.toNat x := fun x hx => by
    unfold inPflHdr4 at hx; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  intro x hx
  rcases hP with hEq | hEq
  · subst hEq
    have hp : inSpanNat pData PflOff.size.toNat x := ⟨hx.1, by have := hx.2; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := UInt64.le_iff_toNat_le.mp hL.l1.pLo; change ACC_MEM_LO.toNat ≤ _ at this; unfold inSpanNat at hx; omega
    refine ⟨hLo, fun hr => ?_⟩
    rcases hr with hd | hm | hhl | hhs | hll | hls
    · exact hDisj hL.l1.dp x hd hp
    · exact hDisj hL.l1.mp x hm hp
    · unfold inSpanNat at hx; unfold inPflHdr4 at hhl; omega
    · exact hDisj hL.p12 x hp (hHdrInPfl x hhs)
    · have hN := legPtrAt_toNat hL.l1.pHi hSL; unfold inSpanNat at hx hll; rw [hN] at hll; unfold legByteOff at hll; have : PflOff.headerSize.toNat = 144 := rfl; omega
    · exact hDisj hL.p12 x hp (hLegInPfl hL.l2.pHi hSS x hls)
  · subst hEq
    have hp : inSpanNat pData PflOff.size.toNat x := ⟨hx.1, by have := hx.2; have : PflOff.size.toNat = 976 := rfl; omega⟩
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := by have := UInt64.le_iff_toNat_le.mp hL.l2.pLo; change ACC_MEM_LO.toNat ≤ _ at this; unfold inSpanNat at hx; omega
    refine ⟨hLo, fun hr => ?_⟩
    rcases hr with hd | hm | hhl | hhs | hll | hls
    · exact hDisj hL.l2.dp x hd hp
    · exact hDisj hL.l2.mp x hm hp
    · exact hDisj hL.p12 x (hHdrInPfl x hhl) hp
    · unfold inSpanNat at hx; unfold inPflHdr4 at hhs; omega
    · exact hDisj hL.p12 x (hLegInPfl hL.l1.pHi hSL x hll) hp
    · have hN := legPtrAt_toNat hL.l2.pHi hSS; unfold inSpanNat at hx hls; rw [hN] at hls; unfold legByteOff at hls; have : PflOff.headerSize.toNat = 144 := rfl; omega

private theorem cfs_legCloseCapU64 {R : UInt64 → Prop} (mData pflData mid : Ptr) (side : UInt8) :
    CpiFreeSpec R 8 (Program.legCloseCapU64 mData pflData mid side) := by
  unfold Program.legCloseCapU64
  apply cfs_bind0 (cfs_findLegLoop _ _ 8 0 (by decide)); intro _
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure 0)
  intro _; apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro _
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure 0)
  intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure 0)
  intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure 0)
  intro _; apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure _)
  intro _; apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _; exact cfs_pure _

theorem cfs_proportionalRawRedU64 {R : UInt64 → Prop} (qty rLeg rSide oiSide : UInt64) :
    CpiFreeSpec R 8 (Program.proportionalRawRedU64 qty rLeg rSide oiSide) := by
  unfold Program.proportionalRawRedU64
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure _)
  intro _; apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure _)
  intro _; apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _; apply cfs_have; exact cfs_pure _

private theorem cfs_postAdlRawAddU64 {R : UInt64 → Prop} (qty oiSide rawSide : UInt64) :
    CpiFreeSpec R 8 (Program.postAdlRawAddU64 qty oiSide rawSide) := by
  unfold Program.postAdlRawAddU64
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure _)
  intro _; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_ite; · intro _; exact cfs_le (d1 := 0) (d2 := 8) (by omega) (cfs_pure _)
  intro _; apply cfs_bind_le (d1 := 8) (d2 := 0) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _; exact cfs_pure _

theorem findOrAllocLegSlot_lt_max {pflData mktKey mid slot : Ptr} {s s' : SvmState}
    (h : Program.findOrAllocLegSlot pflData mktKey mid s = .ok slot s') :
    slot.toNat < MAX_LEGS.toNat := by
  unfold Program.findOrAllocLegSlot at h
  obtain ⟨ex, t1, ht1, h⟩ := bind_ok_elim h; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ht1; subst t1
  by_cases he : ex < MAX_LEGS
  · simp only [he, ↓reduceIte] at h; obtain ⟨_, t2, ht2, h⟩ := bind_ok_elim h; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ht2; subst t2; cases h; exact UInt64.lt_iff_toNat_lt.mp he
  · simp only [he, ↓reduceIte] at h; obtain ⟨_, t2, _, h⟩ := bind_ok_elim h; obtain ⟨emp, t3, _, h⟩ := bind_ok_elim h
    obtain ⟨_, t4, ht4, h⟩ := bind_ok_elim h; have ⟨hEB, _⟩ := UserSecurity.require_ok_elim ht4
    have hE : slot = emp := by
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h
      obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; obtain ⟨_, _, _, h⟩ := bind_ok_elim h; cases h; rfl
    rw [hE]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEB)

private theorem cfs_tradeCore_mode0
    {dData mData fLData fSData slotL slotS curSlot qty execPrice freshCtx mid : UInt64} {mode : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSL : slotL.toNat < MAX_LEGS.toNat) (hSS : slotS.toNat < MAX_LEGS.toNat) :
    CpiFreeSpec (RTrade dData mData fLData fSData slotL slotS) 720 (do
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      let sL ← loadU8 lpL LegOff.side; let sS ← loadU8 lpS LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let mktNot ← Math.mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (mktNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        Program.creditTradeFee dData mData (← checkedAdd64 fee fee)
        Program.updatePremiumEwma mData qty execPrice markP maxOi' fee
      if sL == SIDE_FLAT then do
        storeU8 lpL LegOff.side SIDE_LONG; storeU64 lpL LegOff.entryK (← loadU64 mData MktOff.kLong); Program.addU64At mData MktOff.activeLegs 1
      if sS == SIDE_FLAT then do
        storeU8 lpS LegOff.side SIDE_SHORT; storeU64 lpS LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At lpL LegOff.rawBasis rawAddL; Program.addU64At lpS LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL')
      storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hFLHNW : fLData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l1.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hFSHNW : fSData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l2.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLNW := legPtrAt_nw hL.l1.pHi hSL; have hSNW := legPtrAt_nw hL.l2.pHi hSS
  let R := RTrade dData mData fLData fSData slotL slotS
  have hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hHL : ∀ x, inPflHdr4 fLData x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hHS : ∀ x, inPflHdr4 fSData x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))
  have hLL : ∀ x, inSpanNat (Program.legPtrAt fLData slotL) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hLS : ∀ x, inSpanNat (Program.legPtrAt fSData slotS) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  have hLog : CpiFreeSpec R 0 (do let mp ← loadU64 mData MktOff.markPrice; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice mp) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  apply cfs_have; apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro sL; apply cfs_bind0 (cfs_loadU8 _ _); intro sS
  apply cfs_bind0 (cfs_require _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 664) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l1.pHi hSL hD hM hHL hLL); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 608) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l2.pHi hSS hD hM hHS hLS); intro _
  apply cfs_bind_le (d1 := 16) (d2 := 592) (by omega) (cfs_applyExecSpread_hdr true hFLHNW hFSHNW hHL hHS); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiL; apply cfs_bind0 (cfs_loadU64 _ _); intro oiS
  apply cfs_bind0 (cfs_loadU64 _ _); intro rL; apply cfs_bind0 (cfs_loadU64 _ _); intro rS; apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind0 (cfs_checkedAdd64 _ _); intro oiL'; apply cfs_bind0 (cfs_checkedAdd64 _ _); intro oiS'
  apply cfs_bind0 (cfs_require _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro markP; apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 584) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 8) (d2 := 576) (by omega) (cfs_postAdlRawAddU64 _ _ _); intro rawAddL
  apply cfs_bind_le (d1 := 8) (d2 := 568) (by omega) (cfs_postAdlRawAddU64 _ _ _); intro rawAddS
  apply cfs_bind0 (cfs_checkedAdd64 _ _); intro rL'; apply cfs_bind0 (cfs_checkedAdd64 _ _); intro rS'; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro _
  apply cfs_bind_le (d1 := 16) (d2 := 552) (by omega) (cfs_computeMarginReq _ _ _); intro _
  apply cfs_have
  have hTail0 : CpiFreeSpec R 480 (do
      if sL == SIDE_FLAT then do
        storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG; storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong); Program.addU64At mData MktOff.activeLegs 1
      if sS == SIDE_FLAT then do
        storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT; storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
    apply cfs_have
    have hAfterSL : CpiFreeSpec R 480 (do
        if sS == SIDE_FLAT then do
          storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT; storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
        Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
        storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
        Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
        Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      apply cfs_have
      have hAfterSS : CpiFreeSpec R 480 (do
          Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
          storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
          storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
          storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
          Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind_le (d1 := 8) (d2 := 472) (by omega) (cfs_deriveAdlU64 _ _); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind_le (d1 := 8) (d2 := 464) (by omega) (cfs_deriveAdlU64 _ _); intro _
        apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
        apply cfs_bind_le (d1 := 40) (d2 := 424) (by omega) (cfs_syncLegMargins_hdr_leg hL.l1.pHi hSL hHL hLL); intro _
        apply cfs_bind_le (d1 := 40) (d2 := 384) (by omega) (cfs_syncLegMargins_hdr_leg hL.l2.pHi hSS hHS hLS); intro _
        apply cfs_bind_le (d1 := 192) (d2 := 192) (by omega) (cfs_requirePortfolioIm _ _ _); intro _
        exact cfs_bind_r0 (cfs_requirePortfolioIm _ _ _) fun _ => hLog
      apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
        apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
        apply cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _; exact hAfterSS
      · intro _; exact hAfterSS
    apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
      apply cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _; exact hAfterSL
    · intro _; exact hAfterSL
  apply cfs_ite
  · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_storeU64_hdr4 hFLHNW (by decide) hHL); intro _
    apply cfs_bind0 (cfs_storeU64_hdr4 hFSHNW (by decide) hHS); intro _
    apply cfs_bind0 (cfs_checkedAdd64 _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 544) (by omega) (cfs_creditTradeFee_dm (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hD hM); intro _
    apply cfs_bind_le (d1 := 24) (d2 := 520) (by omega) (cfs_updatePremiumEwma_m (Nat.le_of_lt hL.l1.mHi) hM); intro _
    exact cfs_le (d1 := 480) (d2 := 520) (by omega) hTail0
  · intro _; exact cfs_le (d1 := 480) (d2 := 552) (by omega) hTail0

private theorem cfs_tradeCore_mode1
    {dData mData fLData fSData slotL slotS curSlot qty execPrice freshCtx mid : UInt64} {mode allowWide : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSL : slotL.toNat < MAX_LEGS.toNat) (hSS : slotS.toNat < MAX_LEGS.toNat) :
    CpiFreeSpec (RTrade dData mData fLData fSData slotL slotS) 720 (do
      SolanaM.require ((← loadU8 (Program.legPtrAt fLData slotL) LegOff.side) == SIDE_LONG && (← loadU8 (Program.legPtrAt fSData slotS) LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis; let rLegS ← loadU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      SolanaM.require (qty <= oiL && qty <= oiS && rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0) PErr.invalidParams
      let capL ← if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL) else do let q ← Math.mulDiv64Ceil rLegL oiL rMktL; pure (if q < oiL then q else oiL)
      let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS) else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
      SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
      let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis rLegS'
      if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWide == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hFLHNW : fLData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l1.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hFSHNW : fSData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l2.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLNW := legPtrAt_nw hL.l1.pHi hSL; have hSNW := legPtrAt_nw hL.l2.pHi hSS
  let R := RTrade dData mData fLData fSData slotL slotS
  have hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hHL : ∀ x, inPflHdr4 fLData x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hHS : ∀ x, inPflHdr4 fSData x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))
  have hLL : ∀ x, inSpanNat (Program.legPtrAt fLData slotL) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hLS : ∀ x, inSpanNat (Program.legPtrAt fSData slotS) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  have hLog : CpiFreeSpec R 0 (do let mp ← loadU64 mData MktOff.markPrice; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice mp) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  apply cfs_bind0 (cfs_loadU8 _ _); intro sL; apply cfs_bind0 (cfs_loadU8 _ _); intro sS
  apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 664) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l1.pHi hSL hD hM hHL hLL); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 608) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l2.pHi hSS hD hM hHS hLS); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiL; apply cfs_bind0 (cfs_loadU64 _ _); intro oiS
  apply cfs_bind0 (cfs_loadU64 _ _); intro rLegL; apply cfs_bind0 (cfs_loadU64 _ _); intro rLegS
  apply cfs_bind0 (cfs_loadU64 _ _); intro rMktL; apply cfs_bind0 (cfs_loadU64 _ _); intro rMktS
  apply cfs_bind0 (cfs_require _ _); intro _
  have hAfterCaps : ∀ capL capS : UInt64, CpiFreeSpec R 592 (do
      SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
      let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis rLegS'
      if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWide == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capL capS => by
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 584) (by omega) (cfs_proportionalRawRedU64 _ _ _ _); intro redL
    apply cfs_bind_le (d1 := 8) (d2 := 576) (by omega) (cfs_proportionalRawRedU64 _ _ _ _); intro redS
    apply cfs_bind0 (cfs_require _ _); intro _; apply cfs_have; apply cfs_have; apply cfs_have; apply cfs_have
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 568) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 560) (by omega) (cfs_deriveAdlU64 _ _); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
    apply cfs_have; apply cfs_have
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
    have hSyncTail : CpiFreeSpec R 320 (do
        Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
        Program.applyExecSpread mData fSData fLData qty execPrice (allowWide == 0)
        let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then
          if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      apply cfs_bind_le (d1 := 40) (d2 := 280) (by omega) (cfs_syncLegMargins_hdr_leg hL.l1.pHi hSL hHL hLL); intro _
      apply cfs_bind_le (d1 := 40) (d2 := 240) (by omega) (cfs_syncLegMargins_hdr_leg hL.l2.pHi hSS hHS hLS); intro _
      apply cfs_bind_le (d1 := 16) (d2 := 224) (by omega) (cfs_applyExecSpread_hdr _ hFSHNW hFLHNW hHS hHL); intro _
      apply cfs_bind0 (cfs_loadU64 _ _); intro _
      have hFreeBoth : CpiFreeSpec R 0 (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
        cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hL.l1.pHi hSL hHL hLL) fun _ => cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hL.l2.pHi hSS hHS hLS) fun _ => hLog
      apply cfs_have; apply cfs_ite
      · intro _; apply cfs_ite
        · intro _; exact cfs_bind_le (d1 := 192) (d2 := 0) (by omega) (cfs_requirePortfolioIm _ _ _) fun _ => hFreeBoth
        · intro _; exact cfs_bind_le (d1 := 192) (d2 := 0) (by omega) (cfs_requirePortfolioIm _ _ _) fun _ => hFreeBoth
      · intro _; exact cfs_le (d1 := 0) (d2 := 224) (by omega) hFreeBoth
    have hAfterRL : CpiFreeSpec R 320 (do
        if rLegS - redS == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
        Program.applyExecSpread mData fSData fLData qty execPrice (allowWide == 0)
        let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then
          if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      apply cfs_have; apply cfs_ite
      · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
        apply cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _; exact hSyncTail
      · intro _; exact hSyncTail
    apply cfs_have; apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
      apply cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _
      exact cfs_le (d1 := 320) (d2 := 560) (by omega) hAfterRL
    · intro _; exact cfs_le (d1 := 320) (d2 := 560) (by omega) hAfterRL
  have hAfterCapL : ∀ capL : UInt64, CpiFreeSpec R 600 (do
      let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS) else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
      SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL
      let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis rLegS'
      if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWide == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then
        if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capL => by
    apply cfs_have; apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_pure _); intro capS; exact cfs_le (d1 := 592) (d2 := 600) (by omega) (hAfterCaps capL capS)
    · intro _; apply cfs_bind_le (d1 := 8) (d2 := 592) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _
      apply cfs_bind0 (cfs_pure _); intro capS; exact hAfterCaps capL capS
  apply cfs_have; apply cfs_ite
  · intro _; apply cfs_bind0 (cfs_pure _); intro capL; exact cfs_le (d1 := 600) (d2 := 608) (by omega) (hAfterCapL capL)
  · intro _; apply cfs_bind_le (d1 := 8) (d2 := 600) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _
    apply cfs_bind0 (cfs_pure _); intro capL; exact hAfterCapL capL

private theorem cfs_tradeCore_mode23
    {dData mData fLData fSData slotL slotS curSlot qty execPrice freshCtx mid oiSide rMktSide : UInt64} {mode : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSL : slotL.toNat < MAX_LEGS.toNat) (hSS : slotS.toNat < MAX_LEGS.toNat) :
    CpiFreeSpec (RTrade dData mData fLData fSData slotL slotS) 720 (do
      let lpSell := Program.legPtrAt fLData slotL; let lpBuy := Program.legPtrAt fSData slotS
      let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      let rSell ← loadU64 lpSell LegOff.rawBasis
      SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
      let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
      SolanaM.require (qty <= capSell) PErr.invalidParams
      let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
      SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
      let rSell' := rSell - rawXfer
      storeU64 lpSell LegOff.rawBasis rSell'
      if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
        Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      if sBuy == SIDE_FLAT then do
        storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
        storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
        Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At lpBuy LegOff.rawBasis rawXfer
      Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hFLHNW : fLData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l1.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hFSHNW : fSData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have := hL.l2.pHi; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLNW := legPtrAt_nw hL.l1.pHi hSL; have hSNW := legPtrAt_nw hL.l2.pHi hSS
  let R := RTrade dData mData fLData fSData slotL slotS
  have hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hHL : ∀ x, inPflHdr4 fLData x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hHS : ∀ x, inPflHdr4 fSData x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))
  have hLL : ∀ x, inSpanNat (Program.legPtrAt fLData slotL) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hLS : ∀ x, inSpanNat (Program.legPtrAt fSData slotS) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  have hLog : CpiFreeSpec R 0 (do let mp ← loadU64 mData MktOff.markPrice; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice mp) :=
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  apply cfs_have; apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro sBuy
  apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 664) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l1.pHi hSL hD hM hHL hLL); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 608) (by omega) (cfs_settleAndRefreshLeg_hdr_leg false false (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hL.l2.pHi hSS hD hM hHS hLS); intro _
  apply cfs_bind0 (cfs_loadU64 _ _); intro rSell; apply cfs_bind0 (cfs_require _ _); intro _
  have hAfterCap : ∀ capSell : UInt64, CpiFreeSpec R 600 (do
      SolanaM.require (qty <= capSell) PErr.invalidParams
      let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
      SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
      let rSell' := rSell - rawXfer
      storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rSell'
      if rSell' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do
        let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
        storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
        Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      if sBuy == SIDE_FLAT then do
        storeU8 (Program.legPtrAt fSData slotS) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
        storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
        Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawXfer
      Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then
        let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
        if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capSell => by
    apply cfs_bind0 (cfs_require _ _); intro _
    apply cfs_bind_le (d1 := 8) (d2 := 592) (by omega) (cfs_proportionalRawRedU64 _ _ _ _); intro rawXfer
    apply cfs_bind0 (cfs_require _ _); intro _; apply cfs_have
    apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
    have hMid23 : CpiFreeSpec R 592 (do
        Program.syncLegMargins mData fLData slotL curSlot
        if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice
        let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
        if fee > 0 then do
          let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
          storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
          Program.updatePremiumEwma mData qty execPrice markP oiSide fee
        if sBuy == SIDE_FLAT then do
          storeU8 (Program.legPtrAt fSData slotS) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
          storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
          Program.addU64At mData MktOff.activeLegs 1
        Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawXfer
        Program.syncLegMargins mData fSData slotS curSlot
        Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then
          let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
          if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      apply cfs_bind_le (d1 := 40) (d2 := 552) (by omega) (cfs_syncLegMargins_hdr_leg hL.l1.pHi hSL hHL hLL); intro _
      have hAfterSpr : CpiFreeSpec R 536 (do
          let markP ← loadU64 mData MktOff.markPrice
          let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then do
            let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
            storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
            Program.updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then do
            storeU8 (Program.legPtrAt fSData slotS) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
            storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
            Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawXfer
          Program.syncLegMargins mData fSData slotS curSlot
          Program.requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then
            let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
            if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotL
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
        apply cfs_bind0 (cfs_loadU64 _ _); intro markP; apply cfs_bind0 (cfs_loadU64 _ _); intro _
        apply cfs_bind_le (d1 := 16) (d2 := 520) (by omega) (cfs_computeMarginReq _ _ _); intro _
        have hAfterFee : CpiFreeSpec R 440 (do
            if sBuy == SIDE_FLAT then do
              storeU8 (Program.legPtrAt fSData slotS) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
              storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
              Program.addU64At mData MktOff.activeLegs 1
            Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawXfer
            Program.syncLegMargins mData fSData slotS curSlot
            Program.requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then
              let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
              if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
            Program.freeLegIfEmpty fLData slotL
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
          have hAfterBuy : CpiFreeSpec R 440 (do
              Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotS curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then
                let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotL
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
            apply cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
            apply cfs_bind_le (d1 := 40) (d2 := 400) (by omega) (cfs_syncLegMargins_hdr_leg hL.l2.pHi hSS hHS hLS); intro _
            apply cfs_bind_le (d1 := 192) (d2 := 208) (by omega) (cfs_requirePortfolioIm _ _ _); intro _
            have hFree : CpiFreeSpec R 0 (do Program.freeLegIfEmpty fLData slotL; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
              cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hL.l1.pHi hSL hHL hLL) fun _ => hLog
            apply cfs_have; apply cfs_ite
            · intro _; apply cfs_have; apply cfs_ite
              · intro _; exact cfs_le (d1 := 192) (d2 := 208) (by omega) (cfs_bind_r0 (cfs_requirePortfolioIm _ _ _) fun _ => hFree)
              · intro _; exact cfs_le (d1 := 0) (d2 := 208) (by omega) hFree
            · intro _; exact cfs_le (d1 := 0) (d2 := 208) (by omega) hFree
          apply cfs_have; apply cfs_ite
          · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
            apply cfs_bind0 (cfs_loadU64 _ _); intro _
            apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hSNW) (by decide) hLS); intro _
            apply cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _; exact hAfterBuy
          · intro _; exact hAfterBuy
        apply cfs_have; apply cfs_ite
        · intro _; apply cfs_bind0 (cfs_loadU64 _ _); intro _; apply cfs_bind0 (cfs_require _ _); intro _
          apply cfs_bind0 (cfs_storeU64_hdr4 hFSHNW (by decide) hHS); intro _
          apply cfs_bind_le (d1 := 8) (d2 := 512) (by omega) (cfs_creditTradeFee_dm (Nat.le_of_lt hL.l1.dHi) (Nat.le_of_lt hL.l1.mHi) hD hM); intro _
          apply cfs_bind_le (d1 := 24) (d2 := 488) (by omega) (cfs_updatePremiumEwma_m (Nat.le_of_lt hL.l1.mHi) hM); intro _
          exact cfs_le (d1 := 440) (d2 := 488) (by omega) hAfterFee
        · intro _; exact cfs_le (d1 := 440) (d2 := 520) (by omega) hAfterFee
      apply cfs_have; apply cfs_ite
      · intro _; exact cfs_bind_le (d1 := 16) (d2 := 536) (by omega) (cfs_applyExecSpread_hdr true hFSHNW hFLHNW hHS hHL) fun _ => hAfterSpr
      · intro _; exact cfs_bind_le (d1 := 16) (d2 := 536) (by omega) (cfs_applyExecSpread_hdr true hFLHNW hFSHNW hHL hHS) fun _ => hAfterSpr
    apply cfs_have; apply cfs_ite
    · intro _; apply cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hLL); intro _
      apply cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) (Nat.le_of_lt hL.l1.mHi) (by decide) hM); intro _; exact hMid23
    · intro _; exact hMid23
  apply cfs_have; apply cfs_ite
  · intro _; apply cfs_bind0 (cfs_pure _); intro capSell; exact cfs_le (d1 := 600) (d2 := 608) (by omega) (hAfterCap capSell)
  · intro _; apply cfs_bind_le (d1 := 8) (d2 := 600) (by omega) (cfs_mulDiv64Ceil _ _ _); intro _
    apply cfs_bind0 (cfs_pure _); intro capSell; exact hAfterCap capSell

/-- **Compiled `Program.tradeCore` Other-Leg Isolation**:
    Across ALL 4 modes (`0, 1, 2, 3`), any active leg `slotB` on `fLData` or `fSData` belonging to
    a DIFFERENT market (`leg[slotB].market ≠ mktKey`) has all 104 bytes **BIT-IDENTICAL**! -/
private theorem tradeCore_preserves_other_leg
    {dData mData fLData fSData argsPtr pData slotB : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSlotB : slotB.toNat < MAX_LEGS.toNat)
    (hP : pData = fLData ∨ pData = fSData)
    (hActB : s.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0)
    (hMkNe : LeanSVM.Verify.readPubkey s (Program.legPtrAt pData slotB + LegOff.market) ≠
             LeanSVM.Verify.readPubkey s (s.readU64 argsPtr))
    (hMkKeyBnd : ACC_MEM_LO.toNat ≤ (s.readU64 argsPtr).toNat ∧ (s.readU64 argsPtr).toNat + 32 < 2 ^ 64 ∧
      (∀ x, inSpanNat (s.readU64 argsPtr) 32 x → ¬ inSpanNat fLData PflOff.size.toNat x ∧ ¬ inSpanNat fSData PflOff.size.toNat x))
    (hCall : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    (∀ x : UInt64, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 768 := by
  have hPflNW : pData.toNat + PflOff.size.toNat < 2 ^ 64 := hP.elim (fun h => h ▸ hL.l1.pHi) (fun h => h ▸ hL.l2.pHi)
  have hPflLo : ACC_MEM_LO.toNat ≤ pData.toNat := hP.elim (fun h => h ▸ UInt64.le_iff_toNat_le.mp hL.l1.pLo) (fun h => h ▸ UInt64.le_iff_toNat_le.mp hL.l2.pLo)
  have hBNW := legPtrAt_nw hPflNW hSlotB
  have hLpBNat := legPtrAt_toNat hPflNW hSlotB
  have hBLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt pData slotB).toNat := by rw [hLpBNat]; unfold legByteOff; omega
  have hMkOff := u64_add_nw (a := Program.legPtrAt pData slotB) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hLegNotOther : ∀ {f1 f2 : Ptr}, UserSecurity.spansDisjoint f1 PflOff.size f2 PflOff.size → f1.toNat + PflOff.size.toNat < 2 ^ 64 →
      ∀ x, inSpanNat (Program.legPtrAt f1 slotB) PflOff.legStride.toNat x → ¬ inSpanNat f2 PflOff.size.toNat x := fun hD hf1 x hx hf2 => by
    have hN := legPtrAt_toNat hf1 hSlotB; unfold UserSecurity.spansDisjoint at hD; unfold inSpanNat at hx hf2; rw [hN] at hx; unfold legByteOff at hx
    rw [show PflOff.legStride.toNat = 104 from rfl] at hx; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl
    rcases hD with d | d <;> omega
  have hMagNotOther : ∀ {f1 f2 : Ptr}, UserSecurity.spansDisjoint f1 PflOff.size f2 PflOff.size →
      ∀ x, inSpanNat f1 4 x → ¬ inSpanNat f2 PflOff.size.toNat x := fun hD x hx hf2 => by
    unfold UserSecurity.spansDisjoint at hD; unfold inSpanNat at hx hf2; have : PflOff.size.toNat = 976 := rfl; rcases hD with d | d <;> omega
  have hMagNotLeg : ∀ {f sl : Ptr}, f.toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
      ∀ x, inSpanNat f 4 x → ¬ inSpanNat (Program.legPtrAt f sl) PflOff.legStride.toNat x := fun hf hsl x hx hl => by
    have hN := legPtrAt_toNat hf hsl; unfold inSpanNat at hx hl; rw [hN] at hl; unfold legByteOff at hl; have : PflOff.headerSize.toNat = 144 := rfl; omega
  unfold Program.tradeCore at hCall
  obtain ⟨mktKeyPtr, s1, h1, k⟩ := bind_ok_elim hCall; have ⟨hMkE, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  rw [show argsPtr + 0 = argsPtr from u64_add_0 argsPtr] at hMkE; subst hMkE
  obtain ⟨mode, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨allowWide, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h3; subst s3
  obtain ⟨qty, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  obtain ⟨execPrice, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  obtain ⟨freshCtx, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h7; subst s7
  obtain ⟨st, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h8; subst s8
  obtain ⟨curSlot, sClk, hClk, k⟩ := bind_ok_elim k
  have ⟨_, _, hSpLeC, hSpDrC, hMC⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  obtain ⟨mid, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h9; subst s9
  have hActC : sClk.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 := by
    change sClk.mem _ ≠ 0; rwa [hMC _ (by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; omega) id]
  have hMkNeC : LeanSVM.Verify.readPubkey sClk (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey sClk (s.readU64 argsPtr) := by
    have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hMkOff]; omega) (by rw [hMkOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hMC x hx id)
    have h2 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) hMkKeyBnd.1 hMkKeyBnd.2.1 (fun x hx _ => hMC x hx id)
    rwa [h1, h2]
  have hRSub : ∀ {sl1 sl2 : UInt64}, sl1.toNat < MAX_LEGS.toNat → sl2.toNat < MAX_LEGS.toNat →
      ∀ x, RTrade dData mData fLData fSData sl1 sl2 x →
        inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨
        inSpanNat fLData PflOff.size.toNat x ∨ inSpanNat fSData PflOff.size.toNat x := fun h1 h2 x hx => by
    have hLegIn : ∀ {f sl : Ptr}, f.toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
        inSpanNat (Program.legPtrAt f sl) PflOff.legStride.toNat x → inSpanNat f PflOff.size.toNat x := fun hf hs hl => by
      have hN := legPtrAt_toNat hf hs; unfold inSpanNat at hl ⊢; rw [hN] at hl; unfold legByteOff at hl
      rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
    have hHdrIn : ∀ {f : Ptr}, inPflHdr4 f x → inSpanNat f PflOff.size.toNat x := fun hh => by
      unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    rcases hx with a | b | c | d | e | f
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl (hHdrIn c)))
    · exact Or.inr (Or.inr (Or.inr (hHdrIn d)))
    · exact Or.inr (Or.inr (Or.inl (hLegIn hL.l1.pHi h1 e)))
    · exact Or.inr (Or.inr (Or.inr (hLegIn hL.l2.pHi h2 f)))
  have hAfterLog : ∀ {slotL slotS : UInt64} {sA : SvmState} {m : SolanaM Unit},
      slotL.toNat < MAX_LEGS.toNat → slotS.toNat < MAX_LEGS.toNat →
      ((pData = fLData ∧ slotL ≠ slotB) ∨ (pData = fSData ∧ slotS ≠ slotB)) →
      sA.stackSp.toNat ≤ s.stackSp.toNat → s.stackSp.toNat ≤ sA.stackSp.toNat + 40 →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → sA.mem x = s.mem x) →
      (∀ x, inSpanNat pData 4 x → sA.mem x = s.mem x) →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → sA.mem x = s.mem x) →
      CpiFreeSpec (RTrade dData mData fLData fSData slotL slotS) 720 m → m sA = .ok () s' →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 768 := by
    intro slotL slotS sA m hSL hSS hCase hSpALe hSpADr hMA hMagA hOutA hCfsM hRun
    have ⟨_, _, hLe, hDr, hM⟩ := hCfsM.2 sA () s' (by omega) (by omega) hRun
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hd hm hl hs => ?_, by omega, by omega⟩
    · have ⟨hLo, hNR⟩ := not_in_RTrade_of_other_leg hL hSL hSS hSlotB hCase x hx
      exact (hM x hLo hNR).trans (hMA x hx)
    · have ⟨hLo, hNR⟩ := not_in_RTrade_of_magic hL hSL hSS hP x hx
      exact (hM x hLo hNR).trans (hMagA x hx)
    · exact (hM x hx (fun hr => by rcases hRSub hSL hSS x hr with a | b | c | d; exact hd a; exact hm b; exact hl c; exact hs d)).trans (hOutA x hx hd hm hl hs)
  by_cases hm0 : (mode == 0) = true
  · simp only [hm0, ↓reduceIte] at k
    obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha2; subst a2
    obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha3; subst a3
    obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k
    have ha4Eq : a4 = sClk := by unfold Program.checkOracleFresh at ha4; obtain ⟨_, b1, hb1, ha4⟩ := bind_ok_elim ha4; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1; obtain ⟨_, b2, hb2, ha4⟩ := bind_ok_elim ha4; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2; exact (UserSecurity.require_ok_elim ha4).2
    subst a4
    obtain ⟨slotL, a5, ha5, k⟩ := bind_ok_elim k
    obtain ⟨slotS, a6, ha6, k⟩ := bind_ok_elim k
    have ⟨hSL, hSp5, hM5, hMag5, hLNe', hMk5⟩ : slotL.toNat < MAX_LEGS.toNat ∧ a5.stackSp = sClk.stackSp ∧
        (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → a5.mem x = s.mem x) ∧
        (∀ x, inSpanNat pData 4 x → a5.mem x = s.mem x) ∧
        (pData = fLData → slotL ≠ slotB) ∧
        (∀ x, inSpanNat (s.readU64 argsPtr) 32 x → a5.mem x = sClk.mem x) := by
      rcases hP with hPL | hPS
      · subst hPL
        have ⟨hSL, hNe, hSp, hM⟩ := findOrAllocLegSlot_other_leg hL.l1.pHi hSlotB (by omega) hActC hMkNeC ha5
        exact ⟨hSL, hSp, fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => leg_disjoint_from_hdr hL.l1.pHi hSlotB x hx ⟨by unfold inPflHdr4 at hh; omega, hh.2⟩) (leg_inSpan_disjoint hL.l1.pHi hSlotB hSL hNe.symm x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => by unfold inSpanNat at hx; unfold inPflHdr4 at hh; omega) (hMagNotLeg hL.l1.pHi hSL x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id), fun _ => hNe,
          fun x hx => hM x (by unfold inSpanNat at hx; omega) (fun hh => (hMkKeyBnd.2.2 x hx).1 (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
            (fun hl => (hMkKeyBnd.2.2 x hx).1 (by have hN := legPtrAt_toNat hL.l1.pHi hSL; unfold inSpanNat at hl ⊢; rw [hN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega))⟩
      · subst hPS
        have hCfs := cfs_findOrAllocLegSlot_in (R := fun x => inSpanNat fLData PflOff.size.toNat x) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l1.pHi (fun _ hx => hx)
        have ⟨_, _, hLe, hDr, hM⟩ := hCfs.2 sClk slotL a5 (Nat.zero_le _) (by omega) ha5
        have hNePF : pData ≠ fLData := fun heq => by have hd := hL.p12; unfold UserSecurity.spansDisjoint at hd; rw [heq] at hd; have : PflOff.size.toNat = 976 := rfl; rcases hd with d | d <;> omega
        exact ⟨findOrAllocLegSlot_lt_max ha5, UInt64.toNat_inj.mp (by omega),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hLegNotOther (Or.symm hL.p12) hL.l2.pHi x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hMagNotOther (Or.symm hL.p12) x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id),
          fun hEq => absurd hEq hNePF, fun x hx => hM x (by unfold inSpanNat at hx; omega) (hMkKeyBnd.2.2 x hx).1⟩
    have ⟨hSS, hSp6, hM6, hMag6, hCase⟩ : slotS.toNat < MAX_LEGS.toNat ∧ a6.stackSp = sClk.stackSp ∧
        (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → a6.mem x = s.mem x) ∧
        (∀ x, inSpanNat pData 4 x → a6.mem x = s.mem x) ∧
        ((pData = fLData ∧ slotL ≠ slotB) ∨ (pData = fSData ∧ slotS ≠ slotB)) := by
      rcases hP with hPL | hPS
      · subst hPL
        have hCfs := cfs_findOrAllocLegSlot_in (R := fun x => inSpanNat fSData PflOff.size.toNat x) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l2.pHi (fun _ hx => hx)
        have ⟨_, _, hLe, hDr, hM⟩ := hCfs.2 a5 slotS a6 (Nat.zero_le _) (by rw [hSp5]; omega) ha6
        exact ⟨findOrAllocLegSlot_lt_max ha6, UInt64.toNat_inj.mp (by rw [hSp5] at hLe hDr; omega),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hLegNotOther hL.p12 hL.l1.pHi x hx)).trans (hM5 x hx),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hMagNotOther hL.p12 x hx)).trans (hMag5 x hx), Or.inl ⟨rfl, hLNe' rfl⟩⟩
      · subst hPS
        have hAct5 : a5.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 := by
          change a5.mem _ ≠ 0; rwa [hM5 _ ⟨by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; exact Nat.le_refl _, by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; have : PflOff.legStride.toNat = 104 := rfl; omega⟩]
        have hMkNe5 : LeanSVM.Verify.readPubkey a5 (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey a5 (s.readU64 argsPtr) := by
          have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := a5) (s2 := s) (by rw [hMkOff]; omega) (by rw [hMkOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
            (fun x _ hx => hM5 x ⟨by unfold inSpanNat at hx; rw [hMkOff] at hx; omega, by unfold inSpanNat at hx; rw [hMkOff] at hx; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega⟩)
          have h2 := ChainLift.readPubkey_eq_of_mem_agree (s1 := a5) (s2 := sClk) hMkKeyBnd.1 hMkKeyBnd.2.1 (fun x _ hx => hMk5 x hx)
          have h3 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) hMkKeyBnd.1 hMkKeyBnd.2.1 (fun x hx _ => hMC x hx id)
          rwa [h1, h2, h3]
        have ⟨hSS, hNe, hSp, hM⟩ := findOrAllocLegSlot_other_leg hL.l2.pHi hSlotB (by rw [hSp5]; omega) hAct5 hMkNe5 ha6
        exact ⟨hSS, hSp.trans hSp5, fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => leg_disjoint_from_hdr hL.l2.pHi hSlotB x hx ⟨by unfold inPflHdr4 at hh; omega, hh.2⟩) (leg_inSpan_disjoint hL.l2.pHi hSlotB hSS hNe.symm x hx)).trans (hM5 x hx),
          fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => by unfold inSpanNat at hx; unfold inPflHdr4 at hh; omega) (hMagNotLeg hL.l2.pHi hSS x hx)).trans (hMag5 x hx), Or.inr ⟨rfl, hNe⟩⟩
    have hOut6 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → a6.mem x = s.mem x := fun x hx _ _ hl hs => by
      have ⟨_, _, _, _, hML⟩ := (cfs_findOrAllocLegSlot_in (R := fun y => inSpanNat fLData PflOff.size.toNat y) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l1.pHi (fun _ hy => hy)).2 sClk slotL a5 (Nat.zero_le _) (by omega) ha5
      have ⟨_, _, _, _, hMS⟩ := (cfs_findOrAllocLegSlot_in (R := fun y => inSpanNat fSData PflOff.size.toNat y) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l2.pHi (fun _ hy => hy)).2 a5 slotS a6 (Nat.zero_le _) (by rw [hSp5]; omega) ha6
      exact ((hMS x hx hs).trans (hML x hx hl)).trans (hMC x hx id)
    exact hAfterLog hSL hSS hCase (by rw [hSp6]; exact hSpLeC) (by rw [hSp6]; exact hSpDrC) hM6 hMag6 hOut6 (cfs_tradeCore_mode0 hL hSL hSS) k
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at k
    by_cases hm1 : (mode == 1) = true
    · simp only [hm1, ↓reduceIte] at k
      obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
      obtain ⟨slotL, a2, ha2, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha2; subst a2
      obtain ⟨slotS, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
      obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSLB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
      rcases Bool.and_eq_true _ _ |>.mp hSLB with ⟨hLB, hSB⟩
      have hSL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
      have hSS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
      obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; obtain ⟨ha5e, hMkLU⟩ := UserSecurity.requireKeyEq_ok_pure ha5; subst a5
      obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; obtain ⟨ha6e, hMkSU⟩ := UserSecurity.requireKeyEq_ok_pure ha6; subst a6
      have hCase : (pData = fLData ∧ slotL ≠ slotB) ∨ (pData = fSData ∧ slotS ≠ slotB) := by
        have hToV : ∀ p q, UserSecurity.readPubkey sClk p = UserSecurity.readPubkey sClk q → LeanSVM.Verify.readPubkey sClk p = LeanSVM.Verify.readPubkey sClk q := fun p q h => by
          unfold UserSecurity.readPubkey at h; unfold LeanSVM.Verify.readPubkey; injection h with w0 w1 w2 w3; rw [w0, w1, w2, w3]
        rcases hP with hPL | hPS
        · subst hPL; exact Or.inl ⟨rfl, fun heq => hMkNeC (by rw [← heq]; exact (hToV _ _ hMkLU).symm)⟩
        · subst hPS; exact Or.inr ⟨rfl, fun heq => hMkNeC (by rw [← heq]; exact (hToV _ _ hMkSU).symm)⟩
      exact hAfterLog hSL hSS hCase hSpLeC hSpDrC (fun x hx => hMC x (by unfold inSpanNat at hx; omega) id) (fun x hx => hMC x (by unfold inSpanNat at hx; omega) id) (fun x hx _ _ _ _ => hMC x hx id) (cfs_tradeCore_mode1 hL hSL hSS) k
    · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at k
      by_cases hm23 : (mode == 2 || mode == 3) = true
      · simp only [hm23, ↓reduceIte] at k
        obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
        have hAfterFresh : ∀ sF : SvmState, sF = sClk →
            (do let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
                let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
                SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
                let slotSell ← Program.findLegLoop fLData mid 0
                SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
                let lpSell := Program.legPtrAt fLData slotSell
                Program.requireKeyEq (s.readU64 argsPtr) (lpSell + LegOff.market) PErr.marketMismatch
                SolanaM.require ((← loadU8 lpSell LegOff.side) == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
                let slotBuy ← Program.findOrAllocLegSlot fSData (s.readU64 argsPtr) mid
                let lpBuy := Program.legPtrAt fSData slotBuy
                let sBuy ← loadU8 lpBuy LegOff.side
                SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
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
                  let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                  storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
                  Program.updatePremiumEwma mData qty execPrice markP oiSide fee
                if sBuy == SIDE_FLAT then do
                  storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                  storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                  Program.addU64At mData MktOff.activeLegs 1
                Program.addU64At lpBuy LegOff.rawBasis rawXfer
                Program.syncLegMargins mData fSData slotBuy curSlot
                Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then
                  let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                  if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) sF = .ok () s' →
                (∀ x : UInt64, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
                (∀ x : UInt64, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
                (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
                  ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
                  ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
                s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 768 := by
          intro sF hsF; subst sF; intro k2
          obtain ⟨oiSide, b1, hb1, k2⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1
          obtain ⟨rMktSide, b2, hb2, k2⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2
          obtain ⟨_, b3, hb3, k2⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb3; subst b3
          obtain ⟨slotL, b4, hb4, k2⟩ := bind_ok_elim k2; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ hb4; subst b4
          obtain ⟨_, b5, hb5, k2⟩ := bind_ok_elim k2; have ⟨hSLB, _⟩ := UserSecurity.require_ok_elim hb5; subst b5
          have hSL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSLB)
          obtain ⟨_, b6, hb6, k2⟩ := bind_ok_elim k2; obtain ⟨hb6e, hMkLU⟩ := UserSecurity.requireKeyEq_ok_pure hb6; subst b6
          obtain ⟨_, b7, hb7, k2⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hb7; subst b7
          obtain ⟨_, b8, hb8, k2⟩ := bind_ok_elim k2; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb8; subst b8
          obtain ⟨slotS, b9, hb9, k2⟩ := bind_ok_elim k2
          have ⟨hSS, hSp9, hM9, hMag9, hCase⟩ : slotS.toNat < MAX_LEGS.toNat ∧ b9.stackSp = sClk.stackSp ∧
              (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → b9.mem x = s.mem x) ∧
              (∀ x, inSpanNat pData 4 x → b9.mem x = s.mem x) ∧
              ((pData = fLData ∧ slotL ≠ slotB) ∨ (pData = fSData ∧ slotS ≠ slotB)) := by
            rcases hP with hPL | hPS
            · subst hPL
              have hMkL : LeanSVM.Verify.readPubkey sClk (s.readU64 argsPtr) = LeanSVM.Verify.readPubkey sClk (Program.legPtrAt pData slotL + LegOff.market) := by
                unfold UserSecurity.readPubkey at hMkLU; unfold LeanSVM.Verify.readPubkey; injection hMkLU with w0 w1 w2 w3; rw [w0, w1, w2, w3]
              have hNeL : slotL ≠ slotB := fun heq => hMkNeC (by rw [← heq]; exact hMkL.symm)
              have hCfs := cfs_findOrAllocLegSlot_in (R := fun x => inSpanNat fSData PflOff.size.toNat x) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l2.pHi (fun _ hx => hx)
              have ⟨_, _, hLe, hDr, hM⟩ := hCfs.2 sClk slotS b9 (Nat.zero_le _) (by omega) hb9
              exact ⟨findOrAllocLegSlot_lt_max hb9, UInt64.toNat_inj.mp (by omega),
                fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hLegNotOther hL.p12 hL.l1.pHi x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id),
                fun x hx => (hM x (by unfold inSpanNat at hx; omega) (hMagNotOther hL.p12 x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id), Or.inl ⟨rfl, hNeL⟩⟩
            · subst hPS
              have ⟨hSS, hNeS, hSp, hM⟩ := findOrAllocLegSlot_other_leg hL.l2.pHi hSlotB (by omega) hActC hMkNeC hb9
              exact ⟨hSS, hSp, fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => leg_disjoint_from_hdr hL.l2.pHi hSlotB x hx ⟨by unfold inPflHdr4 at hh; omega, hh.2⟩) (leg_inSpan_disjoint hL.l2.pHi hSlotB hSS hNeS.symm x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id),
                fun x hx => (hM x (by unfold inSpanNat at hx; omega) (fun hh => by unfold inSpanNat at hx; unfold inPflHdr4 at hh; omega) (hMagNotLeg hL.l2.pHi hSS x hx)).trans (hMC x (by unfold inSpanNat at hx; omega) id), Or.inr ⟨rfl, hNeS⟩⟩
          have hOut9 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
              ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → b9.mem x = s.mem x := fun x hx _ _ _ hs => by
            have ⟨_, _, _, _, hMS⟩ := (cfs_findOrAllocLegSlot_in (R := fun y => inSpanNat fSData PflOff.size.toNat y) (mktKey := s.readU64 argsPtr) (mid := mid) hL.l2.pHi (fun _ hy => hy)).2 sClk slotS b9 (Nat.zero_le _) (by omega) hb9
            exact (hMS x hx hs).trans (hMC x hx id)
          exact hAfterLog hSL hSS hCase (by rw [hSp9]; exact hSpLeC) (by rw [hSp9]; exact hSpDrC) hM9 hMag9 hOut9 (cfs_tradeCore_mode23 hL hSL hSS) k2
        by_cases hStA : (st == STATUS_ACTIVE) = true
        · simp only [hStA, ↓reduceIte] at k
          obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k
          have ha2Eq : a2 = sClk := by unfold Program.checkOracleFresh at ha2; obtain ⟨_, b1, hb1, ha2⟩ := bind_ok_elim ha2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb1; subst b1; obtain ⟨_, b2, hb2, ha2⟩ := bind_ok_elim ha2; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2; exact (UserSecurity.require_ok_elim ha2).2
          exact hAfterFresh a2 ha2Eq k
        · simp only [hStA, Bool.false_eq_true, ↓reduceIte] at k; exact hAfterFresh sClk rfl k
      · simp only [hm23, Bool.false_eq_true, ↓reduceIte] at k; unfold SolanaM.fail at k; cases k

/-! ### Stack-above preservation (`SS`) for `tradeCore`, `tradeNettedCore`, and `settleMatcherOffersLoop` -/

private def SS (lo d : Nat) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s v s', d ≤ s.stackSp.toNat → s.stackSp.toNat ≤ lo → lo ≤ STACK_MEM_HI.toNat → m s = .ok v s' →
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + d ∧
    (∀ x : UInt64, lo ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x)

private theorem ss_le {lo d1 d2 : Nat} {α : Type} {m : SolanaM α} (hle : d1 ≤ d2) (h : SS lo d1 m) : SS lo d2 m :=
  fun s v s' hLo hSp hHi hOk => let ⟨a, b, c⟩ := h s v s' (by omega) hSp hHi hOk; ⟨a, by omega, c⟩

private theorem ss_pure_eq {lo : Nat} {α : Type} {m : SolanaM α} (hp : ∀ s v s', m s = .ok v s' → s' = s) : SS lo 0 m :=
  fun _ _ _ _ _ _ h => by rw [hp _ _ _ h]; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem ss_pure {lo : Nat} {α : Type} (v : α) : SS lo 0 (pure v) := ss_pure_eq fun _ _ _ h => by cases h; rfl
private theorem ss_fail {lo : Nat} {α : Type} (e : UInt64) : SS lo 0 (SolanaM.fail e : SolanaM α) := fun _ _ _ _ _ _ h => by unfold SolanaM.fail at h; cases h
private theorem ss_require {lo : Nat} (c : Bool) (e : UInt64) : SS lo 0 (SolanaM.require c e) := ss_pure_eq fun _ _ _ h => (UserSecurity.require_ok_elim h).2
private theorem ss_loadU8 {lo : Nat} (p off : Ptr) : SS lo 0 (loadU8 p off) := ss_pure_eq fun _ _ _ h => (UserSecurity.loadU8_ok_pure h).2
private theorem ss_rawLoadU8 {lo : Nat} (p : Ptr) : SS lo 0 (rawLoadU8 p) := ss_pure_eq fun _ _ _ h => by unfold rawLoadU8 at h; cases h; rfl
private theorem ss_loadU16 {lo : Nat} (p off : Ptr) : SS lo 0 (loadU16 p off) := ss_pure_eq fun _ _ _ h => (UserSecurity.loadU16_ok_pure h).2
private theorem ss_loadU32 {lo : Nat} (p off : Ptr) : SS lo 0 (loadU32 p off) := ss_pure_eq fun _ _ _ h => (UserSecurity.loadU32_ok_pure h).2
private theorem ss_loadU64 {lo : Nat} (p off : Ptr) : SS lo 0 (loadU64 p off) := ss_pure_eq fun _ _ _ h => (UserSecurity.loadU64_ok_pure h).2
private theorem ss_rawLoadU64 {lo : Nat} (p : Ptr) : SS lo 0 (rawLoadU64 p) := ss_pure_eq fun _ _ _ h => by unfold rawLoadU64 at h; cases h; rfl
private theorem ss_dataLen {lo : Nat} (a : AccountView) : SS lo 0 (AccountView.dataLen a) := ss_rawLoadU64 _
private theorem ss_checkedAdd64 {lo : Nat} (a b : UInt64) : SS lo 0 (checkedAdd64 a b) := ss_pure_eq fun _ _ _ h => (UserSecurity.checkedAdd64_ok_pure h).2.2.2
private theorem ss_checkedSub64 {lo : Nat} (a b e : UInt64) : SS lo 0 (checkedSub64 a b e) := ss_pure_eq fun _ _ _ h => (UserSecurity.checkedSub64_ok_pure h).2.2.2
private theorem ss_pubkeyEq {lo : Nat} (a b : Ptr) : SS lo 0 (pubkeyEq a b) := ss_pure_eq fun _ _ _ h => (UserSecurity.pubkeyEq_ok_pure h).1
private theorem ss_requireKeyEq {lo : Nat} (a b e : Ptr) : SS lo 0 (Program.requireKeyEq a b e) := ss_pure_eq fun _ _ _ h => (UserSecurity.requireKeyEq_ok_pure h).1

private theorem ss_log64 {lo : Nat} (a b c d e : UInt64) : SS lo 0 (log64 a b c d e) :=
  fun _ _ _ _ _ _ h => let ⟨hM, hSp, _, _⟩ := UserSecurity.log64_ok_pure h
    ⟨by rw [hSp]; exact Nat.le_refl _, by rw [hSp]; exact Nat.le_refl _, fun _ _ _ => by rw [hM]⟩

private theorem ss_bind_le {lo d d1 d2 : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hsum : d1 + d2 ≤ d) (hm : SS lo d1 m) (hf : ∀ a, SS lo d2 (f a)) : SS lo d (m >>= f) :=
  fun s v s'' hLo hSp hHi hOk => by
    obtain ⟨a, s1, h1, h2⟩ := bind_ok_elim hOk
    have ⟨le1, dr1, m1⟩ := hm s a s1 (by omega) hSp hHi h1
    have ⟨le2, dr2, m2⟩ := hf a s1 v s'' (by omega) (Nat.le_trans le1 hSp) hHi h2
    exact ⟨Nat.le_trans le2 le1, by omega, fun x hx1 hx2 => (m2 x hx1 hx2).trans (m1 x hx1 hx2)⟩

private theorem ss_bind0 {lo d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SS lo 0 m) (hf : ∀ a, SS lo d (f a)) : SS lo d (m >>= f) := ss_bind_le (by omega) hm hf

private theorem ss_bind_r0 {lo d : Nat} {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : SS lo d m) (hf : ∀ a, SS lo 0 (f a)) : SS lo d (m >>= f) := ss_bind_le (by omega) hm hf

private theorem ss_have {lo d : Nat} {α β : Type} {v : α} {f : α → SolanaM β} (h : SS lo d (f v)) : SS lo d (let x := v; f x) := h

private theorem ss_jp1 {lo d d2 : Nat} {α β : Type} {jp : α → SolanaM β} {body : (α → SolanaM β) → SolanaM β}
    (hjp : ∀ a, SS lo d2 (jp a)) (hbody : ∀ f : α → SolanaM β, (∀ a, SS lo d2 (f a)) → SS lo d (body f)) :
    SS lo d (let f := jp; body f) := hbody jp hjp

private theorem ss_ite {lo d : Nat} {α : Type} {c : Prop} [Decidable c] {t e : SolanaM α}
    (ht : c → SS lo d t) (he : ¬ c → SS lo d e) : SS lo d (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]; exact ht hc; exact he hc

private theorem ss_rawStoreU64_acc {lo : Nat} {p v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + 8 < 2 ^ 64) :
    SS lo 0 (rawStoreU64 p v) := fun _ _ _ _ _ _ h => by
  unfold rawStoreU64 at h; cases h
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi => UserSecurity.mem_writeU64_outside_pure _ _ x v hNW (fun ⟨h1, _⟩ => by omega)⟩

private theorem ss_storeU8_acc {lo : Nat} {p off : Ptr} {v : UInt8} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat < 2 ^ 64) :
    SS lo 0 (storeU8 p off v) := fun _ _ _ _ _ _ h => by
  unfold storeU8 rawStoreU8 at h; cases h
  have hbo := u64_add_nw (a := p) (b := off) hNW
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi => mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩

private theorem ss_storeU64_acc {lo : Nat} {p off v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) :
    SS lo 0 (storeU64 p off v) := fun _ _ _ _ _ _ h => by
  unfold storeU64 rawStoreU64 at h; cases h
  have hbo := u64_add_nw (a := p) (b := off) (by omega)
  exact ⟨Nat.le_refl _, Nat.le_refl _, fun x _ hxHi => UserSecurity.mem_writeU64_outside_pure _ _ x v (by rw [hbo]; omega) (fun ⟨h1, _⟩ => by rw [hbo] at h1; omega)⟩

private theorem ss_addU64At_acc {lo : Nat} {p off d : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) :
    SS lo 0 (Program.addU64At p off d) := ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_checkedAdd64 _ _) fun _ => ss_storeU64_acc hAcc hNW

private theorem ss_subU64At_acc {lo : Nat} {p off d : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + off.toNat + 8 < 2 ^ 64) :
    SS lo 0 (Program.subU64At p off d) := ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_checkedSub64 _ _ _) fun _ => ss_storeU64_acc hAcc hNW

private theorem ss_dex_add {lo : Nat} {d : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ DexOff.size.toNat := by decide) : SS lo 0 (Program.addU64At d off v) := ss_addU64At_acc hAcc (by omega)
private theorem ss_dex_sub {lo : Nat} {d : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ DexOff.size.toNat := by decide) : SS lo 0 (Program.subU64At d off v) := ss_subU64At_acc hAcc (by omega)
private theorem ss_mkt_u8 {lo : Nat} {m : Ptr} (off : Ptr) {v : UInt8} (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64) (hOff : off.toNat < MktOff.size.toNat := by decide) : SS lo 0 (storeU8 m off v) := ss_storeU8_acc hAcc (by omega)
private theorem ss_mkt_u64 {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SS lo 0 (storeU64 m off v) := ss_storeU64_acc hAcc (by omega)
private theorem ss_mkt_add {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SS lo 0 (Program.addU64At m off v) := ss_addU64At_acc hAcc (by omega)
private theorem ss_mkt_sub {lo : Nat} {m : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hNW : m.toNat + MktOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ MktOff.size.toNat := by decide) : SS lo 0 (Program.subU64At m off v) := ss_subU64At_acc hAcc (by omega)
private theorem ss_pfl_u8 {lo : Nat} {p : Ptr} (off : Ptr) {v : UInt8} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hOff : off.toNat < PflOff.size.toNat := by decide) : SS lo 0 (storeU8 p off v) := ss_storeU8_acc hAcc (by omega)
private theorem ss_pfl_u64 {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SS lo 0 (storeU64 p off v) := ss_storeU64_acc hAcc (by omega)
private theorem ss_pfl_add {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SS lo 0 (Program.addU64At p off v) := ss_addU64At_acc hAcc (by omega)
private theorem ss_pfl_sub {lo : Nat} {p : Ptr} (off : Ptr) {v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat := by decide) : SS lo 0 (Program.subU64At p off v) := ss_subU64At_acc hAcc (by omega)

private theorem ss_leg_u8 {lo : Nat} {p sl off : Ptr} {v : UInt8} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : sl.toNat < MAX_LEGS.toNat) (hOff : off.toNat < PflOff.legStride.toNat := by decide) :
    SS lo 0 (storeU8 (Program.legPtrAt p sl) off v) :=
  ss_storeU8_acc (by rw [legPtrAt_toNat hNW hLt]; unfold legByteOff; omega) (by have := legPtrAt_nw hNW hLt; omega)

private theorem ss_leg_u64 {lo : Nat} {p sl off v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : sl.toNat < MAX_LEGS.toNat) (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat := by decide) :
    SS lo 0 (storeU64 (Program.legPtrAt p sl) off v) :=
  ss_storeU64_acc (by rw [legPtrAt_toNat hNW hLt]; unfold legByteOff; omega) (by have := legPtrAt_nw hNW hLt; omega)

private theorem ss_leg_add {lo : Nat} {p sl off v : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ p.toNat) (hNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : sl.toNat < MAX_LEGS.toNat) (hOff : off.toNat + 8 ≤ PflOff.legStride.toNat := by decide) :
    SS lo 0 (Program.addU64At (Program.legPtrAt p sl) off v) :=
  ss_addU64At_acc (by rw [legPtrAt_toNat hNW hLt]; unfold legByteOff; omega) (by have := legPtrAt_nw hNW hLt; omega)

private theorem ss_pubkeyCopy_acc {lo : Nat} {dst src : Ptr} (hAcc : ACC_MEM_LO.toNat ≤ dst.toNat) (hNW : dst.toNat + 32 < 2 ^ 64) : SS lo 0 (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  have h8n : (8 : UInt64).toNat = 8 := rfl; have h16n : (16 : UInt64).toNat = 16 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl
  have h8 := u64_add_nw (a := dst) (b := 8) (by omega)
  have h16 := u64_add_nw (a := dst) (b := 16) (by omega)
  have h24 := u64_add_nw (a := dst) (b := 24) (by omega)
  exact ss_bind0 (ss_rawLoadU64 _) fun _ => ss_bind0 (ss_rawStoreU64_acc hAcc (by omega)) fun _ =>
    ss_bind0 (ss_rawLoadU64 _) fun _ => ss_bind0 (ss_rawStoreU64_acc (by rw [h8]; omega) (by rw [h8]; omega)) fun _ =>
    ss_bind0 (ss_rawLoadU64 _) fun _ => ss_bind0 (ss_rawStoreU64_acc (by rw [h16]; omega) (by rw [h16]; omega)) fun _ =>
    ss_bind0 (ss_rawLoadU64 _) fun _ => ss_rawStoreU64_acc (by rw [h24]; omega) (by rw [h24]; omega)

private theorem ss_zeroWordsLoop_acc {lo : Nat} {base : Ptr} (n : Nat) (off nw : UInt64)
    (hn : nw.toNat = n) (hAcc : ACC_MEM_LO.toNat ≤ base.toNat) (hNW : base.toNat + off.toNat + n * 8 < 2 ^ 64) :
    SS lo 0 (Program.zeroWordsLoop base off nw) := by
  induction n generalizing off nw with
  | zero => have h0 : nw = 0 := UInt64.toNat_inj.mp hn; subst h0; unfold Program.zeroWordsLoop; simp only [beq_self_eq_true, ↓reduceDIte]; exact ss_pure ()
  | succ k ih =>
    have hne : (nw == 0) = false := by simp [beq_eq_false_iff_ne]; intro h; rw [h] at hn; cases hn
    unfold Program.zeroWordsLoop; simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    have h8 := u64_add_nw (a := off) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hSub := u64_sub_nw (a := nw) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact ss_bind0 (ss_storeU64_acc hAcc (by omega)) fun _ =>
      ih (off + 8) (nw - 1) (by rw [hSub]; have : (1 : UInt64).toNat = 1 := rfl; omega) (by rw [h8]; have : (8 : UInt64).toNat = 8 := rfl; omega)

private theorem ss_mulDiv64 {lo : Nat} (a b d : UInt64) : SS lo 8 (Math.mulDiv64 a b d) := fun s q s' hLo hSp _ h => by
  have ⟨_, _, hsp, hmem⟩ := Math.mulDiv64_ok_spec a b d q s s' hLo h
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSub := u64_sub_nw (a := s.stackSp) (b := 8) (by omega)
  exact ⟨by rcases hsp with h1 | h1 <;> rw [h1]; exact Nat.le_refl _; rw [hSub]; omega,
         by rcases hsp with h1 | h1 <;> rw [h1]; omega; rw [hSub]; omega,
         fun x hx _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem ss_mulDiv64Ceil {lo : Nat} (a b d : UInt64) : SS lo 8 (Math.mulDiv64Ceil a b d) := fun s q s' hLo hSp _ h => by
  have ⟨_, _, hsp, hmem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s s' hLo h
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have hSub := u64_sub_nw (a := s.stackSp) (b := 8) (by omega)
  exact ⟨by rcases hsp with h1 | h1 <;> rw [h1]; exact Nat.le_refl _; rw [hSub]; omega,
         by rcases hsp with h1 | h1 <;> rw [h1]; omega; rw [hSub]; omega,
         fun x hx _ => hmem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩

private theorem ss_mulDiv64Sat {lo : Nat} (a b d : UInt64) : SS lo 8 (Program.mulDiv64Sat a b d) := by
  unfold Program.mulDiv64Sat; exact ss_ite (fun _ => ss_le (by omega) (ss_pure _)) (fun _ => ss_mulDiv64 a b d)

private theorem ss_mulDiv64CeilSat {lo : Nat} (a b d : UInt64) : SS lo 8 (Program.mulDiv64CeilSat a b d) := by
  unfold Program.mulDiv64CeilSat
  exact ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ =>
    ss_bind_r0 (ss_mulDiv64 a b d) fun _ => ss_ite (fun _ => ss_pure _) fun _ =>
      ss_ite (fun _ => ss_ite (fun _ => ss_pure _) fun _ => ss_pure _) (fun _ => ss_ite (fun _ => ss_pure _) fun _ => ss_pure _)

private theorem ss_getClockSlot {lo : Nat} : SS lo 40 Program.getClockSlot := fun s _ s' hLo hSp hHi h => by
  unfold Program.getClockSlot at h
  obtain ⟨buf, s1, hAl, k1⟩ := bind_ok_elim h; unfold stackAlloc rawStackAlloc at hAl; cases hAl
  obtain ⟨rc, s2, hClk, k2⟩ := bind_ok_elim k1
  obtain ⟨_, s3, hReq, k3⟩ := bind_ok_elim k2; have ⟨hRc0, hs3⟩ := UserSecurity.require_ok_elim hReq; rw [hs3] at k3
  have ⟨_, hs'⟩ := UserSecurity.loadU64_ok_pure k3; rw [hs']
  have hAl40 : ((40 : UInt64) + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat = 40 := by decide
  have hSub := u64_sub_nw (a := s.stackSp) (b := (40 + 7) &&& 0xFFFFFFFFFFFFFFF8) (by rw [hAl40]; omega)
  unfold sysGetClock at hClk
  by_cases hb0 : (s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) == 0) = true
  · simp only [hb0, ↓reduceIte] at hClk; cases hClk; exact absurd hRc0 (by decide)
  · have hb0f : (s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) == 0) = false := Bool.eq_false_iff.mpr hb0
    simp only [hb0f, Bool.false_eq_true, ↓reduceIte] at hClk; cases hClk
    let b := s.stackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8)
    have hbN : b.toNat = s.stackSp.toNat - 40 := by dsimp only [b]; rw [hSub, hAl40]
    have hHiB : STACK_MEM_HI.toNat = 0x300000000 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hb8 := u64_add_nw (a := b) (b := 8) (by omega); have hb16 := u64_add_nw (a := b) (b := 16) (by omega)
    have hb24 := u64_add_nw (a := b) (b := 24) (by omega); have hb32 := u64_add_nw (a := b) (b := 32) (by omega)
    refine ⟨by change b.toNat ≤ s.stackSp.toNat; omega, by change s.stackSp.toNat ≤ b.toNat + 40; omega, fun x hxLo _ => ?_⟩
    show (((((s.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64 (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp).mem x = s.mem x
    rw [UserSecurity.mem_writeU64_outside_pure _ (b + 32) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
        UserSecurity.mem_writeU64_outside_pure _ (b + 24) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
        UserSecurity.mem_writeU64_outside_pure _ (b + 16) x _ (by omega) (fun ⟨_, h2⟩ => by omega),
        UserSecurity.mem_writeU64_outside_pure _ (b + 8)  x _ (by omega) (fun ⟨_, h2⟩ => by omega),
        UserSecurity.mem_writeU64_outside_pure _ b        x _ (by omega) (fun ⟨_, h2⟩ => by omega)]

private theorem ss_checkOracleFresh {lo : Nat} (m cur : Ptr) : SS lo 0 (Program.checkOracleFresh m cur) :=
  ss_pure_eq fun _ _ _ h => by
    unfold Program.checkOracleFresh at h
    obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at k1
    obtain ⟨_, s2, h2, k2⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure h2).2] at k2
    exact (UserSecurity.require_ok_elim k2).2

private theorem ss_findLegLoop {lo : Nat} (p mid : Ptr) (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) :
    SS lo 0 (Program.findLegLoop p mid i) := by
  induction rem generalizing i with
  | zero => have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega); unfold Program.findLegLoop; simp only [hge, ↓reduceDIte]; exact ss_pure _
  | succ k ih =>
    have hlt : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    unfold Program.findLegLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_nw (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact ss_bind0 (ss_loadU8 _ _) fun _ => ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
      ss_ite (fun _ => ss_pure _) fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega))
      (fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega))

private theorem ss_findEmptySlotLoop {lo : Nat} (p : Ptr) (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) :
    SS lo 0 (Program.findEmptySlotLoop p i) := by
  induction rem generalizing i with
  | zero => have hge : i ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega); unfold Program.findEmptySlotLoop; simp only [hge, ↓reduceDIte]; exact ss_pure _
  | succ k ih =>
    have hlt : ¬ (i ≥ MAX_LEGS) := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    unfold Program.findEmptySlotLoop; simp only [hlt, ↓reduceDIte]
    have h1 := u64_add_nw (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact ss_bind0 (ss_loadU8 _ _) fun _ => ss_ite (fun _ => ss_pure _) fun _ => ih (i + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)

private theorem ss_computeMarginReq {lo : Nat} (e mp b : UInt64) : SS lo 16 (Program.computeMarginReq e mp b) := by
  unfold Program.computeMarginReq; exact ss_ite (fun _ => ss_le (by omega) (ss_pure 0)) fun _ =>
    ss_bind_le (d1 := 8) (d2 := 8) (by omega) (ss_mulDiv64Ceil _ _ _) fun _ => ss_mulDiv64Ceil _ _ _

private theorem ss_computeMarginWithFloor {lo : Nat} (e mp b fl : UInt64) : SS lo 16 (Program.computeMarginWithFloor e mp b fl) := by
  unfold Program.computeMarginWithFloor; exact ss_ite (fun _ => ss_le (by omega) (ss_pure 0)) fun _ => ss_bind_r0 (ss_computeMarginReq _ _ _) fun _ => ss_pure _

private theorem ss_legEffectiveQty {lo : Nat} (m lp : Ptr) : SS lo 8 (Program.legEffectiveQty m lp) := by
  unfold Program.legEffectiveQty; exact ss_bind0 (ss_loadU8 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
    ss_ite (fun _ => ss_le (by omega) (ss_pure 0)) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_mulDiv64 _ _ _

private theorem ss_haircutPayoutU64 {lo : Nat} (p r t : UInt64) : SS lo 8 (Program.haircutPayoutU64 p r t) := by
  unfold Program.haircutPayoutU64; exact ss_ite (fun _ => ss_le (by omega) (ss_pure 0)) fun _ => ss_mulDiv64 p _ t

private theorem ss_legCloseCapU64 {lo : Nat} (m p mid : Ptr) (side : UInt8) : SS lo 8 (Program.legCloseCapU64 m p mid side) := by
  unfold Program.legCloseCapU64
  apply ss_bind0 (ss_findLegLoop p mid 8 0 (by decide)); intro _
  apply ss_ite (fun _ => ss_le (by omega) (ss_pure 0)); intro _; apply ss_have
  apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_ite (fun _ => ss_le (by omega) (ss_pure 0)); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_ite (fun _ => ss_le (by omega) (ss_pure 0)); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_ite (fun _ => ss_le (by omega) (ss_pure 0)); intro _
  apply ss_ite (fun _ => ss_le (by omega) (ss_pure _)); intro _
  exact ss_bind_r0 (ss_mulDiv64Ceil _ _ _) fun _ => ss_pure _

private theorem ss_requirePortfolioIm {lo : Nat} (p fCtx cur : Ptr) : SS lo 192 (Program.requirePortfolioIm p fCtx cur) := by
  have hFindArr : ∀ arr lpKey rem (i cnt : UInt64), cnt.toNat - i.toNat = rem → SS lo 0 (Program.findMktInArrLoop arr lpKey i cnt) := fun arr lpKey rem => by
    induction rem with
    | zero => intro i cnt hrem; have hge : ¬ (i < cnt) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
              unfold Program.findMktInArrLoop; simp only [hge, ↓reduceDIte]; exact ss_pure 0
    | succ k ih => intro i cnt hrem; have hlt : i < cnt := UInt64.lt_iff_toNat_lt.mpr (by omega)
                   unfold Program.findMktInArrLoop; simp only [hlt, ↓reduceDIte]
                   have h1 := u64_add_nw (a := i) (b := 1) (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
                   exact ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_pubkeyEq _ _) fun _ =>
                     ss_ite (fun _ => ss_pure _) fun _ => ih (i + 1) cnt (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hFindTr : ∀ lpKey n (c r : UInt64), r.toNat = n → SS lo 0 (Program.findMktInTrailLoop c lpKey r) := fun lpKey n => by
    induction n with
    | zero => intro c r hr; have hng : ¬ (r > 0) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; have : (0 : UInt64).toNat = 0 := rfl; omega
              unfold Program.findMktInTrailLoop; simp only [hng, ↓reduceDIte]; exact ss_pure 0
    | succ k ih => intro c r hr; have hgt : r > 0 := UInt64.lt_iff_toNat_lt.mpr (by have : (0 : UInt64).toNat = 0 := rfl; omega)
                   unfold Program.findMktInTrailLoop; simp only [hgt, ↓reduceDIte]
                   have hSub := u64_sub_nw (a := r) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
                   have hNext : SS lo 0 (do let nxt ← AccountView.nextCursor c; Program.findMktInTrailLoop nxt lpKey (r - 1)) :=
                     ss_bind0 (ss_pure_eq fun _ _ _ h => UserSecurity.nextCursor_ok_pure h) fun _ =>
                       ih _ (r - 1) (by rw [hSub]; have : (1 : UInt64).toNat = 1 := rfl; omega)
                   exact ss_bind0 (ss_rawLoadU8 _) fun _ =>
                     ss_ite (fun _ => ss_bind0 (ss_pubkeyEq _ _) fun _ => ss_ite (fun _ => ss_pure _) fun _ => hNext) fun _ => hNext
  have hVerMkt : ∀ lp mFound progId, SS lo 24 (Program.verifyLegFreshAgainstMkt p lp mFound progId cur true) := fun lp mFound progId => by
    unfold Program.verifyLegFreshAgainstMkt
    apply ss_bind0 (ss_requireKeyEq _ _ _); intro _; apply ss_bind0 (ss_dataLen _); intro _
    apply ss_bind0 (ss_require _ _); intro _; apply ss_have
    apply ss_bind0 (ss_loadU32 _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
    apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
    apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU8 _ _); intro _
    exact ss_ite
      (fun _ => ss_bind0 (ss_require _ _) fun _ => ss_bind0 (ss_require _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
        ss_bind0 (ss_loadU8 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ =>
        ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
        ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
        ss_bind_le (d1 := 8) (d2 := 16) (by omega) (ss_mulDiv64 _ _ _) fun _ =>
        ss_bind_r0 (ss_computeMarginWithFloor _ _ _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_require _ _)
      (fun _ => ss_bind0 (ss_require _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
        ss_bind_le (d1 := 8) (d2 := 16) (by omega) (ss_mulDiv64CeilSat _ _ _) fun _ =>
        ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_checkedAdd64 _ _) fun _ =>
        ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_checkedAdd64 _ _) fun _ => ss_le (by omega) (ss_require _ _))
  have hVer : ∀ lp, SS lo 24 (Program.verifyLegMktFresh p lp fCtx cur true) := fun lp => by
    unfold Program.verifyLegMktFresh
    apply ss_bind0 (ss_loadU64 _ _); intro progId; apply ss_bind0 (ss_loadU64 _ _); intro mktArr
    apply ss_bind0 (ss_loadU64 _ _); intro nArr; apply ss_bind0 (ss_loadU64 _ _); intro trailStart
    apply ss_bind0 (ss_loadU64 _ _); intro trailCnt; apply ss_have
    apply ss_jp1 (d2 := 24) (fun m1 =>
      ss_jp1 (d2 := 24) (fun mFound => ss_bind0 (ss_require _ _) fun _ => hVerMkt lp mFound progId) fun _ hF =>
      ss_ite (fun _ => ss_bind0 (ss_pure _) hF) fun _ =>
        ss_ite (fun _ => ss_bind0 (hFindTr _ _ _ _ rfl) hF) fun _ => ss_bind0 (ss_pure 0) hF) fun _ hM1 =>
    ss_ite (fun _ => ss_bind0 (hFindArr _ _ _ _ _ rfl) hM1) fun _ => ss_bind0 (ss_pure 0) hM1
  have hLoop : ∀ rem (idx : UInt64), idx.toNat + rem = MAX_LEGS.toNat → SS lo (rem * 24) (Program.checkAllLegsFreshLoop p fCtx cur idx true) := fun rem => by
    induction rem with
    | zero => intro idx hrem; have hge : idx ≥ MAX_LEGS := UInt64.le_iff_toNat_le.mpr (by omega)
              unfold Program.checkAllLegsFreshLoop; simp only [hge, ↓reduceDIte]; exact ss_pure ()
    | succ k ih =>
      intro idx hrem
      have hIdxLt : idx.toNat < MAX_LEGS.toNat := by omega
      have hlt : ¬ (idx ≥ MAX_LEGS) := fun hge => by have := UInt64.le_iff_toNat_le.mp hge; omega
      have h1 := u64_add_nw (a := idx) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hNext := ih (idx + 1) (by rw [h1]; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hAfterF : SS lo ((k + 1) * 24) (if (fCtx != 0) = true then do Program.verifyLegMktFresh p (Program.legPtrAt p idx) fCtx cur true; Program.checkAllLegsFreshLoop p fCtx cur (idx + 1) true else Program.checkAllLegsFreshLoop p fCtx cur (idx + 1) true) :=
        ss_ite (fun _ => ss_bind_le (d1 := 24) (d2 := k * 24) (by omega) (hVer _) fun _ => hNext) fun _ => ss_le (by omega) hNext
      unfold Program.checkAllLegsFreshLoop; simp only [hlt, ↓reduceDIte]
      apply ss_have; apply ss_bind0 (ss_loadU8 _ _); intro _
      exact ss_ite (fun _ => ss_bind0 (ss_loadU8 _ _) fun _ =>
        ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ =>
          ss_ite (fun _ => ss_bind0 (ss_loadU8 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ => hAfterF)
            fun _ => hAfterF)
          fun _ => ss_le (by omega) hNext)
        fun _ => ss_le (by omega) hNext
  unfold Program.requirePortfolioIm
  exact ss_bind_r0 (hLoop 8 0 (by decide)) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
    ss_bind0 (ss_checkedAdd64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_require _ _

private theorem ss_syncLegMargins {lo : Nat} {m p sl cur : Ptr}
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + PflOff.size.toNat < 2 ^ 64) (hsl : sl.toNat < MAX_LEGS.toNat) :
    SS lo 40 (Program.syncLegMargins m p sl cur) := by
  unfold Program.syncLegMargins
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind_le (d1 := 8) (d2 := 32) (by omega) (ss_legEffectiveQty m _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind_le (d1 := 16) (d2 := 16) (by omega) (ss_computeMarginWithFloor _ _ _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind_r0 (ss_computeMarginWithFloor _ _ _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_have; apply ss_have
  apply ss_bind0 (ss_checkedAdd64 _ _); intro _; apply ss_bind0 (ss_checkedAdd64 _ _); intro _
  apply ss_bind0 (ss_pfl_u64 PflOff.totalMm hp hnw); intro _
  apply ss_bind0 (ss_pfl_u64 PflOff.totalIm hp hnw); intro _
  apply ss_bind0 (ss_leg_u64 hp hnw hsl (by decide)); intro _
  apply ss_bind0 (ss_leg_u64 hp hnw hsl (by decide)); intro _
  apply ss_bind0 (ss_leg_u64 hp hnw hsl (by decide)); intro _
  apply ss_bind0 (ss_leg_u8 hp hnw hsl (by decide)); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_leg_u8 hp hnw hsl (by decide)); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _
  exact ss_ite (fun _ => ss_bind0 (ss_leg_u64 hp hnw hsl (by decide)) fun _ => ss_bind0 (ss_pfl_sub PflOff.totalLockedMm hp hnw) fun _ => ss_pfl_add PflOff.capital hp hnw)
    fun _ => ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_ite (fun _ => ss_bind0 (ss_pfl_u64 PflOff.capital hp hnw) fun _ => ss_bind0 (ss_pfl_add PflOff.totalLockedMm hp hnw) fun _ => ss_leg_u64 hp hnw hsl (by decide)) fun _ => ss_pure ()) fun _ => ss_pure ()

private theorem ss_freeLegIfEmpty {lo : Nat} {p sl : Ptr}
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + PflOff.size.toNat < 2 ^ 64) (hsl : sl.toNat < MAX_LEGS.toNat) :
    SS lo 0 (Program.freeLegIfEmpty p sl) := by
  have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt p sl).toNat := by rw [legPtrAt_toNat hnw hsl]; unfold legByteOff; omega
  have hLpHi := legPtrAt_nw hnw hsl
  unfold Program.freeLegIfEmpty; apply ss_have; apply ss_bind0 (ss_loadU8 _ _); intro _
  apply ss_ite _ (fun _ => ss_pure ()); intro _
  apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_ite _ (fun _ => ss_pure ()); intro _
  exact ss_bind0 (ss_zeroWordsLoop_acc 13 0 _ (by decide) hLpLo (by have : (0 : UInt64).toNat = 0 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)) fun _ =>
    ss_bind0 (ss_loadU8 _ _) fun _ => ss_pfl_u8 PflOff.legCount hp hnw

private theorem ss_settleAndRefreshLeg {lo : Nat} {d m p sl cur : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ d.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ m.toNat) (hPAcc : ACC_MEM_LO.toNat ≤ p.toNat)
    (hDNW : d.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : m.toNat + MktOff.size.toNat < 2 ^ 64)
    (hPNW : p.toNat + PflOff.size.toNat < 2 ^ 64) (hLt : sl.toNat < MAX_LEGS.toNat) :
    SS lo 56 (Program.settleAndRefreshLeg d m p sl cur false false) := by
  have hCr : ∀ cap, SS lo 0 (Program.creditMarketFromLoser d m cap) := fun cap => by
    unfold Program.creditMarketFromLoser; apply ss_bind0 (ss_loadU64 _ _); intro fronted
    have hA : SS lo 0 (do if cap - (if cap < fronted then cap else fronted) > 0 then Program.addU64At m MktOff.realizedPool (cap - (if cap < fronted then cap else fronted)); Program.addU64At d DexOff.totalResidual (cap - (if cap < fronted then cap else fronted))) :=
      ss_ite (fun _ => ss_bind0 (ss_mkt_add MktOff.realizedPool hMAcc hMNW) fun _ => ss_dex_add DexOff.totalResidual hDAcc hDNW) fun _ => ss_pure ()
    exact ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.insFronted hMAcc hMNW) fun _ => ss_bind0 (ss_mkt_add MktOff.insurance hMAcc hMNW) fun _ => ss_bind0 (ss_dex_add DexOff.totalInsurance hDAcc hDNW) fun _ => hA) fun _ => hA
  have hRF : ∀ pp rp tp ai, SS lo 0 (Program.realizeFrontedPnl d m p pp rp tp ai) := fun pp rp tp ai => by
    unfold Program.realizeFrontedPnl; refine ss_bind0 (ss_checkedAdd64 _ _) fun _ => ss_ite (fun _ => ?_) (fun _ => ss_pure pp)
    exact ss_have <| ss_have <| ss_jp1 (d2 := 0) (fun _ =>
      ss_jp1 (d2 := 0) (fun _ => ss_bind0 (ss_pfl_add PflOff.capital hPAcc hPNW) fun _ => ss_bind0 (ss_dex_add DexOff.totalCapital hDAcc hDNW) fun _ => ss_bind0 (ss_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ => ss_pure 0) fun _ hjp2 =>
      ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.insurance hMAcc hMNW) fun _ => ss_bind0 (ss_dex_sub DexOff.totalInsurance hDAcc hDNW) fun _ => ss_bind0 (ss_mkt_add MktOff.insFronted hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
      ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ => ss_bind0 (ss_dex_sub DexOff.totalResidual hDAcc hDNW) hjp1) fun _ => hjp1 ()
  have hReal : ∀ posPnl, SS lo 8 (Program.realizeWinnerPnl d m p posPnl cur false) := fun posPnl => by
    unfold Program.realizeWinnerPnl
    refine ss_ite (fun _ => ss_le (by omega) (ss_pure 0)) fun _ =>
      ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU8 _ _) fun _ => ss_ite (fun _ => ?_) (fun _ => ?_)
    · exact ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <|
        ss_ite (fun _ => ss_le (by omega) (ss_pure posPnl)) fun _ =>
          ss_bind_r0 (ss_haircutPayoutU64 _ _ _) fun _ =>
          ss_jp1 (d2 := 0) (fun _ => ss_bind0 (ss_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
            ss_jp1 (d2 := 0) (fun _ => ss_pure 0) fun _ hjp2 => ss_ite (fun _ => ss_bind0 (ss_mkt_u8 MktOff.deficitMode hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
          ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ => ss_bind0 (ss_dex_sub DexOff.totalResidual hDAcc hDNW) fun _ =>
            ss_bind0 (ss_pfl_add PflOff.capital hPAcc hPNW) fun _ => ss_bind0 (ss_dex_add DexOff.totalCapital hDAcc hDNW) hjp1) fun _ => hjp1 ()
    · refine ss_ite (fun _ => ?_) (fun _ => ?_)
      · exact ss_bind_r0 (ss_haircutPayoutU64 _ _ _) fun _ =>
          ss_jp1 (d2 := 0) (fun _ => ss_bind0 (ss_mkt_sub MktOff.totalPosPnl hMAcc hMNW) fun _ => ss_pure 0) fun _ hjp1 =>
          ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.realizedPool hMAcc hMNW) fun _ => ss_bind0 (ss_dex_sub DexOff.totalResidual hDAcc hDNW) fun _ =>
            ss_bind0 (ss_pfl_add PflOff.capital hPAcc hPNW) fun _ => ss_bind0 (ss_dex_add DexOff.totalCapital hDAcc hDNW) hjp1) fun _ => hjp1 ()
      · exact ss_bind0 (ss_loadU16 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <| ss_bind0 (ss_loadU8 _ _) fun _ =>
          ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ =>
          ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_checkedAdd64 _ _) fun _ =>
            ss_jp1 (d2 := 0) (fun _ => ss_have (hRF _ _ _ _)) fun _ hjp =>
            ss_ite (fun _ => ss_le (by omega) (ss_bind0 (ss_pure _) hjp)) fun _ => ss_bind_r0 (ss_mulDiv64 _ _ _) hjp)
            fun _ => ss_le (by omega) (ss_pure posPnl)
  have hWo : ∀ sf, SS lo 0 (Program.writeOffShortfall m sf false) := fun sf => by
    unfold Program.writeOffShortfall
    exact ss_ite (fun _ => ss_pure 0) fun _ =>
      ss_jp1 (d2 := 0) (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <| ss_jp1 (d2 := 0) (fun _ =>
        ss_have <| ss_jp1 (d2 := 0) (fun _ => ss_pure _) fun _ hjp3 => ss_ite (fun _ => ss_bind0 (ss_mkt_u8 MktOff.deficitMode hMAcc hMNW) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
        ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.insFronted hMAcc hMNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
      ss_ite (fun _ => ss_bind0 (ss_fail _) hjp1) fun _ => hjp1 ()
  have hFw : ∀ posPnl loss, SS lo 0 (Program.settleFirewallLoss d m p (Program.legPtrAt p sl) posPnl loss false) := fun posPnl loss => by
    unfold Program.settleFirewallLoss
    exact ss_have <| ss_have <| ss_jp1 (d2 := 0) (fun _ => ss_have <| ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <| ss_jp1 (d2 := 0) (fun _ =>
      ss_have <| ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <| ss_jp1 (d2 := 0) (fun _ => ss_bind0 (hWo _) fun _ =>
        ss_have <| ss_jp1 (d2 := 0) (fun _ => ss_pure _) fun _ hjp4 => ss_ite (fun _ => ss_bind0 (ss_dex_sub DexOff.totalCapital hDAcc hDNW) fun _ => ss_bind0 (hCr _) hjp4) fun _ => hjp4 ()) fun _ hjp3 =>
        ss_ite (fun _ => ss_bind0 (ss_leg_u64 hPAcc hPNW hLt (by decide)) fun _ => ss_bind0 (ss_pfl_sub PflOff.totalLockedMm hPAcc hPNW) hjp3) fun _ => hjp3 ()) fun _ hjp2 =>
      ss_ite (fun _ => ss_bind0 (ss_pfl_u64 PflOff.capital hPAcc hPNW) hjp2) fun _ => hjp2 ()) fun _ hjp1 =>
      ss_ite (fun _ => ss_bind0 (ss_mkt_sub MktOff.totalPosPnl hMAcc hMNW) hjp1) fun _ => hjp1 ()
  have hCs : ∀ pp rg, SS lo 0 (Program.creditSatGain m pp rg) := fun pp rg => by
    unfold Program.creditSatGain; exact ss_bind0 (ss_loadU64 _ _) fun _ => ss_have <| ss_bind0 (ss_mkt_u64 MktOff.totalPosPnl hMAcc hMNW) fun _ => ss_pure _
  unfold Program.settleAndRefreshLeg; apply ss_have
  apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro posPnl0
  have hTail : ∀ pp sf : UInt64, SS lo 48 (do let __x ← Program.realizeWinnerPnl d m p pp cur false; have posPnl : UInt64 := __x; storeU64 (Program.legPtrAt p sl) LegOff.posPnl posPnl; Program.syncLegMargins m p sl cur; pure sf) := fun pp sf =>
    ss_bind_le (d1 := 8) (d2 := 40) (by omega) (hReal pp) fun _ => ss_have <| ss_bind0 (ss_leg_u64 hPAcc hPNW hLt (by decide)) fun _ => ss_bind_r0 (ss_syncLegMargins hPAcc hPNW hLt) fun _ => ss_pure sf
  apply ss_have; apply ss_ite _ (fun _ => ss_le (by omega) (hTail posPnl0 0)); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro kSide; apply ss_bind0 (ss_loadU64 _ _); intro _
  have hInner : ∀ pp sf : UInt64, SS lo 48 (do
      let __r ← storeU64 (Program.legPtrAt p sl) LegOff.entryK kSide
      (fun __r posPnl shortfall => do let __x ← Program.realizeWinnerPnl d m p posPnl cur false; have posPnl : UInt64 := __x; storeU64 (Program.legPtrAt p sl) LegOff.posPnl posPnl; Program.syncLegMargins m p sl cur; pure shortfall) __r pp sf) := fun pp sf =>
    ss_bind0 (ss_leg_u64 hPAcc hPNW hLt (by decide)) fun _ => hTail pp sf
  apply ss_have; apply ss_ite
  · intro _; apply ss_bind_le (d1 := 8) (d2 := 48) (by omega) (ss_mulDiv64Sat _ _ _); intro _; apply ss_bind0 (hCs _ _); intro p'; apply ss_have; exact hInner p' 0
  · intro _; apply ss_ite _ (fun _ => ss_le (by omega) (hInner posPnl0 0)); intro _
    apply ss_bind_le (d1 := 8) (d2 := 48) (by omega) (ss_mulDiv64CeilSat _ _ _); intro _
    apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (hFw _ _); intro pr; apply ss_bind0 (ss_loadU64 _ _); intro _
    apply ss_have; apply ss_ite
    · intro _; apply ss_bind0 (ss_mkt_u64 MktOff.lastRampSlot hMAcc hMNW); intro _; apply ss_have; apply ss_have; exact hInner pr.1 pr.2
    · intro _; apply ss_have; apply ss_have; exact hInner pr.1 pr.2

private theorem ss_deriveAdlU64 {lo : Nat} (oi r : UInt64) : SS lo 8 (Program.deriveAdlU64 oi r) := by
  unfold Program.deriveAdlU64; exact ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ => ss_mulDiv64 _ _ _

private theorem ss_proportionalRawRedU64 {lo : Nat} (q rl rs ois : UInt64) : SS lo 8 (Program.proportionalRawRedU64 q rl rs ois) := by
  unfold Program.proportionalRawRedU64; exact ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ => ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ => ss_bind_r0 (ss_mulDiv64Ceil _ _ _) fun _ => ss_pure _

private theorem ss_postAdlRawAddU64 {lo : Nat} (q ois rs : UInt64) : SS lo 8 (Program.postAdlRawAddU64 q ois rs) := by
  unfold Program.postAdlRawAddU64; exact ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ => ss_bind0 (ss_require _ _) fun _ => ss_ite (fun _ => ss_le (by omega) (ss_pure _)) fun _ => ss_bind_r0 (ss_mulDiv64Ceil _ _ _) fun _ => ss_pure _

private theorem ss_applyExecSpread {lo : Nat} {mData pB pS qty ep : Ptr} (cl : Bool)
    (hb : ACC_MEM_LO.toNat ≤ pB.toNat) (hs : ACC_MEM_LO.toNat ≤ pS.toNat)
    (hbn : pB.toNat + PflOff.size.toNat < 2 ^ 64) (hsn : pS.toNat + PflOff.size.toNat < 2 ^ 64) :
    SS lo 16 (Program.applyExecSpread mData pB pS qty ep cl) := by
  unfold Program.applyExecSpread; apply ss_ite (fun _ => ss_le (by omega) (ss_pure ())); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro markP; apply ss_ite (fun _ => ss_le (by omega) (ss_pure ())); intro _; dsimp only
  have hTail : SS lo 8 (do
      let spread ← Math.mulDiv64Ceil qty (if ep > markP then ep - markP else markP - ep) POS_SCALE
      if spread > 0 then
        if ep > markP then do let cL ← loadU64 pB PflOff.capital; SolanaM.require (decide (cL ≥ spread)) PErr.insufficientFunds; storeU64 pB PflOff.capital (cL - spread); Program.addU64At pS PflOff.capital spread
        else do let cS ← loadU64 pS PflOff.capital; SolanaM.require (decide (cS ≥ spread)) PErr.insufficientFunds; storeU64 pS PflOff.capital (cS - spread); Program.addU64At pB PflOff.capital spread
      else pure ()) :=
    ss_bind_r0 (ss_mulDiv64Ceil _ _ _) fun _ => ss_ite (fun _ => ss_ite
      (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ => ss_bind0 (ss_pfl_u64 PflOff.capital hb hbn) fun _ => ss_pfl_add PflOff.capital hs hsn)
      (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ => ss_bind0 (ss_pfl_u64 PflOff.capital hs hsn) fun _ => ss_pfl_add PflOff.capital hb hbn)) fun _ => ss_pure ()
  exact ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind_le (d1 := 8) (d2 := 8) (by omega) (ss_mulDiv64 _ _ _) fun _ => ss_bind0 (ss_require _ _) fun _ => hTail) fun _ => ss_le (by omega) hTail

private theorem ss_creditTradeFee {lo : Nat} {dData mData tf : Ptr}
    (hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat)
    (hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    SS lo 8 (Program.creditTradeFee dData mData tf) := by
  unfold Program.creditTradeFee; apply ss_bind0 (ss_dex_sub DexOff.totalCapital hDAcc hDNW); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _; dsimp only
  have hAR : ∀ rf : UInt64, SS lo 0 (do
      let remFee := tf - rf
      if remFee > 0 then do if (← loadU64 mData MktOff.fundingCfg) != 0 then Program.addU64At dData DexOff.totalSurplus remFee else do Program.addU64At mData MktOff.insurance remFee; Program.addU64At dData DexOff.totalInsurance remFee
      if rf > 0 then do Program.addU64At mData MktOff.rewardAccrued rf; Program.addU64At dData DexOff.totalRewards rf) := fun rf => by
    dsimp only
    have hR : SS lo 0 (if rf > 0 then do Program.addU64At mData MktOff.rewardAccrued rf; Program.addU64At dData DexOff.totalRewards rf else pure ()) :=
      ss_ite (fun _ => ss_bind0 (ss_mkt_add MktOff.rewardAccrued hMAcc hMNW) fun _ => ss_dex_add DexOff.totalRewards hDAcc hDNW) fun _ => ss_pure ()
    exact ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_ite (fun _ => ss_bind0 (ss_dex_add DexOff.totalSurplus hDAcc hDNW) fun _ => hR) (fun _ => ss_bind0 (ss_mkt_add MktOff.insurance hMAcc hMNW) fun _ => ss_bind0 (ss_dex_add DexOff.totalInsurance hDAcc hDNW) fun _ => hR)) fun _ => hR
  exact ss_ite (fun _ => ss_le (by omega) (ss_bind0 (ss_pure 0) hAR)) fun _ => ss_bind_r0 (ss_mulDiv64 _ _ _) hAR

private theorem ss_updatePremiumEwma {lo : Nat} {mData q ep mp oiRef fee : Ptr}
    (hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat) (hMNW : mData.toNat + MktOff.size.toNat < 2 ^ 64) :
    SS lo 24 (Program.updatePremiumEwma mData q ep mp oiRef fee) := by
  unfold Program.updatePremiumEwma; apply ss_ite (fun _ => ss_le (by omega) (ss_pure ())); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_ite (fun _ => ss_le (by omega) (ss_pure ())); intro _
  apply ss_have; apply ss_have
  apply ss_bind_le (d1 := 8) (d2 := 16) (by omega) (ss_mulDiv64 _ _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_have; apply ss_have; apply ss_have
  apply ss_bind_le (d1 := 8) (d2 := 8) (by omega) (ss_mulDiv64 _ _ _); intro _; apply ss_have
  apply ss_ite (fun _ => ss_le (by omega) (ss_pure ())); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_have
  exact ss_ite
    (fun _ => ss_bind_r0 (ss_mulDiv64 _ _ _) fun _ => ss_bind0 (ss_pure _) fun _ => ss_mkt_u64 MktOff.premiumEwma hMAcc hMNW)
    (fun _ => ss_bind_r0 (ss_mulDiv64 _ _ _) fun _ => ss_bind0 (ss_pure _) fun _ => ss_mkt_u64 MktOff.premiumEwma hMAcc hMNW)

private theorem ss_findOrAllocLegSlot_bind {lo d : Nat} {p mk mid : Ptr} {f : Ptr → SolanaM Unit}
    (hp : ACC_MEM_LO.toNat ≤ p.toNat) (hnw : p.toNat + PflOff.size.toNat < 2 ^ 64)
    (hf : ∀ sl, sl.toNat < MAX_LEGS.toNat → SS lo d (f sl)) : SS lo d (Program.findOrAllocLegSlot p mk mid >>= f) :=
  fun s v s'' hLo hSp hHi hOk => by
    obtain ⟨sl, s1, h1, h2⟩ := bind_ok_elim hOk; unfold Program.findOrAllocLegSlot at h1; obtain ⟨ex, a1, ha1, ka1⟩ := bind_ok_elim h1
    have ⟨le1, dr1, m1⟩ := ss_findLegLoop (lo := lo) p mid 8 0 (by decide) s ex a1 (Nat.zero_le _) hSp hHi ha1
    by_cases hEx : ex < MAX_LEGS
    · simp only [hEx, ↓reduceIte] at ka1; obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(UserSecurity.requireKeyEq_ok_pure ha2).1] at ka2; cases ka2
      have ⟨le2, dr2, m2⟩ := hf sl (UInt64.lt_iff_toNat_lt.mp hEx) s1 v s'' (by omega) (Nat.le_trans le1 hSp) hHi h2
      exact ⟨Nat.le_trans le2 le1, by omega, fun x hx1 hx2 => (m2 x hx1 hx2).trans (m1 x hx1 hx2)⟩
    · simp only [hEx, ↓reduceIte] at ka1; obtain ⟨cnt, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(UserSecurity.loadU8_ok_pure ha2).2] at ka2
      obtain ⟨em, a3, ha3, ka3⟩ := bind_ok_elim ka2
      have ⟨le3, dr3, m3⟩ := ss_findEmptySlotLoop (lo := lo) p 8 0 (by decide) a1 em a3 (Nat.zero_le _) (Nat.le_trans le1 hSp) hHi ha3
      obtain ⟨_, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hEmB, hsa4⟩ := UserSecurity.require_ok_elim ha4; rw [hsa4] at ka4
      have hLt : em.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmB)
      have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt p em).toNat := by rw [legPtrAt_toNat hnw hLt]; unfold legByteOff; omega
      have hLpHi := legPtrAt_nw hnw hLt
      have h16 := u64_add_nw (a := Program.legPtrAt p em) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have hW : SS lo 0 (do
          let lp := Program.legPtrAt p em
          storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.marketId mid
          pubkeyCopy (lp + LegOff.market) mk; storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
          storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0; storeU64 lp LegOff.cachedIm 0
          storeU64 lp LegOff.lastRefreshSlot 0; storeU64 lp LegOff.lockedMm 0
          storeU8 p PflOff.legCount (cnt + 1); pure em) :=
        ss_bind0 (ss_leg_u8 hp hnw hLt (by decide)) fun _ => ss_bind0 (ss_leg_u8 hp hnw hLt (by decide)) fun _ =>
        ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ =>
        ss_bind0 (ss_pubkeyCopy_acc (by rw [h16]; omega) (by rw [h16]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)) fun _ =>
        ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ => ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ =>
        ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ => ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ =>
        ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ => ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ =>
        ss_bind0 (ss_leg_u64 hp hnw hLt (by decide)) fun _ => ss_bind0 (ss_pfl_u8 PflOff.legCount hp hnw) fun _ => ss_pure em
      have ⟨le4, dr4, m4⟩ := hW a3 sl s1 (Nat.zero_le _) (Nat.le_trans le3 (Nat.le_trans le1 hSp)) hHi ka4
      have hSlEq : sl = em := by
        obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4
        obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4
        obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4
        obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; obtain ⟨_, _, _, ka4⟩ := bind_ok_elim ka4; cases ka4; rfl
      have ⟨le2, dr2, m2⟩ := hf sl (hSlEq ▸ hLt) s1 v s'' (by omega) (Nat.le_trans le4 (Nat.le_trans le3 (Nat.le_trans le1 hSp))) hHi h2
      exact ⟨Nat.le_trans le2 (Nat.le_trans le4 (Nat.le_trans le3 le1)), by omega, fun x hx1 hx2 => ((m2 x hx1 hx2).trans (m4 x hx1 hx2)).trans ((m3 x hx1 hx2).trans (m1 x hx1 hx2))⟩

private theorem ss_tradeCore_mode0 {lo : Nat} {dData mData fLData fSData mktKey qty execPrice freshCtx curSlot mid : Ptr} {mode status : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData) :
    SS lo 984 (do
      SolanaM.require (status == STATUS_ACTIVE) PErr.invalidStatus
      SolanaM.require ((← loadU8 mData MktOff.deficitMode) == 0) PErr.adlHaircutActive
      Program.checkOracleFresh mData curSlot
      let slotL ← Program.findOrAllocLegSlot fLData mktKey mid; let slotS ← Program.findOrAllocLegSlot fSData mktKey mid
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      let sL ← loadU8 lpL LegOff.side; let sS ← loadU8 lpS LegOff.side
      SolanaM.require (sL == SIDE_FLAT || sL == SIDE_LONG) PErr.invalidSide
      SolanaM.require (sS == SIDE_FLAT || sS == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      Program.applyExecSpread mData fLData fSData qty execPrice
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rL ← loadU64 mData MktOff.rawBasisLong; let rS ← loadU64 mData MktOff.rawBasisShort
      let maxOi ← loadU64 mData MktOff.maxOi
      let oiL' ← checkedAdd64 oiL qty; let oiS' ← checkedAdd64 oiS qty
      SolanaM.require (oiL' <= maxOi && oiS' <= maxOi) PErr.oiLimitExceeded
      let markP ← loadU64 mData MktOff.markPrice
      let maxOi' := if oiL' > oiS' then oiL' else oiS'
      let totNot' ← Math.mulDiv64Ceil maxOi' markP POS_SCALE
      SolanaM.require (totNot' <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
      let rawAddL ← Program.postAdlRawAddU64 qty oiL rL; let rawAddS ← Program.postAdlRawAddU64 qty oiS rS
      let rL' ← checkedAdd64 rL rawAddL; let rS' ← checkedAdd64 rS rawAddS
      SolanaM.require (rL' <= MAX_RAW && rS' <= MAX_RAW && oiL' <= rL' && oiS' <= rS') PErr.oiLimitExceeded
      let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do
        let cL ← loadU64 fLData PflOff.capital; let cS ← loadU64 fSData PflOff.capital
        SolanaM.require (cL >= fee && cS >= fee) PErr.insufficientFunds
        storeU64 fLData PflOff.capital (cL - fee); storeU64 fSData PflOff.capital (cS - fee)
        let totFee ← checkedAdd64 fee fee
        Program.creditTradeFee dData mData totFee
        Program.updatePremiumEwma mData qty execPrice markP maxOi' fee
      if sL == SIDE_FLAT then do storeU8 lpL LegOff.side SIDE_LONG; storeU64 lpL LegOff.entryK (← loadU64 mData MktOff.kLong); Program.addU64At mData MktOff.activeLegs 1
      if sS == SIDE_FLAT then do storeU8 lpS LegOff.side SIDE_SHORT; storeU64 lpS LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At lpL LegOff.rawBasis rawAddL; Program.addU64At lpS LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.dLo
  have hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.mLo
  have hLAcc : ACC_MEM_LO.toNat ≤ fLData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.pLo
  have hSAcc : ACC_MEM_LO.toNat ≤ fSData.toNat := UInt64.le_iff_toNat_le.mp hL.l2.pLo
  have hDNW := hL.l1.dHi; have hMNW := hL.l1.mHi; have hLNW := hL.l1.pHi; have hSNW := hL.l2.pHi
  have hLog : SS lo 0 (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_bind0 (ss_loadU64 _ _) fun _ => ss_log64 _ _ _ _ _
  apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
  apply ss_bind0 (ss_checkOracleFresh _ _); intro _
  apply ss_findOrAllocLegSlot_bind hLAcc hLNW; intro slotL hLtL; apply ss_findOrAllocLegSlot_bind hSAcc hSNW; intro slotS hLtS
  apply ss_have; apply ss_have; apply ss_bind0 (ss_loadU8 _ _); intro sL; apply ss_bind0 (ss_loadU8 _ _); intro sS
  apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
  apply ss_bind_le (d1 := 56) (d2 := 928) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtL); intro _
  apply ss_bind_le (d1 := 56) (d2 := 872) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtS); intro _
  apply ss_bind_le (d1 := 16) (d2 := 856) (by omega) (ss_applyExecSpread true hLAcc hSAcc hLNW hSNW); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_checkedAdd64 _ _); intro oiL'; apply ss_bind0 (ss_checkedAdd64 _ _); intro oiS'
  apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_have
  apply ss_bind_le (d1 := 8) (d2 := 848) (by omega) (ss_mulDiv64Ceil _ _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
  apply ss_bind_le (d1 := 8) (d2 := 840) (by omega) (ss_postAdlRawAddU64 _ _ _); intro rawAddL
  apply ss_bind_le (d1 := 8) (d2 := 832) (by omega) (ss_postAdlRawAddU64 _ _ _); intro rawAddS
  apply ss_bind0 (ss_checkedAdd64 _ _); intro rL'; apply ss_bind0 (ss_checkedAdd64 _ _); intro rS'
  apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind_le (d1 := 16) (d2 := 816) (by omega) (ss_computeMarginReq _ _ _); intro _
  have hRest0 : SS lo 560 (do
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_bind0 (ss_leg_add hLAcc hLNW hLtL (by decide)) fun _ => ss_bind0 (ss_leg_add hSAcc hSNW hLtS (by decide)) fun _ =>
    ss_bind0 (ss_mkt_u64 MktOff.oiLong hMAcc hMNW) fun _ => ss_bind0 (ss_mkt_u64 MktOff.oiShort hMAcc hMNW) fun _ =>
    ss_bind0 (ss_mkt_u64 MktOff.rawBasisLong hMAcc hMNW) fun _ => ss_bind0 (ss_mkt_u64 MktOff.rawBasisShort hMAcc hMNW) fun _ =>
    ss_bind_le (d1 := 8) (d2 := 552) (by omega) (ss_deriveAdlU64 _ _) fun _ => ss_bind0 (ss_mkt_u64 MktOff.adlLong hMAcc hMNW) fun _ =>
    ss_bind_le (d1 := 8) (d2 := 544) (by omega) (ss_deriveAdlU64 _ _) fun _ => ss_bind0 (ss_mkt_u64 MktOff.adlShort hMAcc hMNW) fun _ =>
    ss_bind_le (d1 := 40) (d2 := 504) (by omega) (ss_syncLegMargins hLAcc hLNW hLtL) fun _ =>
    ss_bind_le (d1 := 40) (d2 := 464) (by omega) (ss_syncLegMargins hSAcc hSNW hLtS) fun _ =>
    ss_bind_le (d1 := 192) (d2 := 272) (by omega) (ss_requirePortfolioIm _ _ _) fun _ =>
    ss_bind_le (d1 := 192) (d2 := 80) (by omega) (ss_requirePortfolioIm _ _ _) fun _ => ss_le (by omega) hLog
  have hAfterSL : SS lo 560 (do
      if sS == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT; storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hSAcc hSNW hLtS (by decide)) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_leg_u64 hSAcc hSNW hLtS (by decide)) fun _ => ss_bind0 (ss_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hRest0) fun _ => hRest0)
  have hTail0 : SS lo 560 (do
      if sL == SIDE_FLAT then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_LONG; storeU64 (Program.legPtrAt fLData slotL) LegOff.entryK (← loadU64 mData MktOff.kLong); Program.addU64At mData MktOff.activeLegs 1
      if sS == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_SHORT; storeU64 (Program.legPtrAt fSData slotS) LegOff.entryK (← loadU64 mData MktOff.kShort); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At (Program.legPtrAt fLData slotL) LegOff.rawBasis rawAddL; Program.addU64At (Program.legPtrAt fSData slotS) LegOff.rawBasis rawAddS
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.requirePortfolioIm fLData freshCtx curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hLAcc hLNW hLtL (by decide)) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_leg_u64 hLAcc hLNW hLtL (by decide)) fun _ => ss_bind0 (ss_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hAfterSL) fun _ => hAfterSL)
  exact ss_have (ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ =>
    ss_bind0 (ss_pfl_u64 PflOff.capital hLAcc hLNW) fun _ => ss_bind0 (ss_pfl_u64 PflOff.capital hSAcc hSNW) fun _ =>
    ss_bind0 (ss_checkedAdd64 _ _) fun _ => ss_bind_le (d1 := 8) (d2 := 808) (by omega) (ss_creditTradeFee hDAcc hMAcc hDNW hMNW) fun _ =>
    ss_bind_le (d1 := 24) (d2 := 784) (by omega) (ss_updatePremiumEwma hMAcc hMNW) fun _ => ss_le (by omega) hTail0) fun _ => ss_le (by omega) hTail0)

private theorem ss_tradeCore_mode1 {lo : Nat} {dData mData fLData fSData mktKey qty execPrice freshCtx curSlot mid : Ptr} {mode allowWideClose status : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData) :
    SS lo 984 (do
      SolanaM.require (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus
      let slotL ← Program.findLegLoop fLData mid 0; let slotS ← Program.findLegLoop fSData mid 0
      SolanaM.require (slotL < MAX_LEGS && slotS < MAX_LEGS) PErr.legNotFound
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      Program.requireKeyEq mktKey (lpL + LegOff.market) PErr.marketMismatch
      Program.requireKeyEq mktKey (lpS + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpL LegOff.side) == SIDE_LONG && (← loadU8 lpS LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      SolanaM.require (qty <= oiL && qty <= oiS && rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0) PErr.invalidParams
      let capL ← if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL) else do let q ← Math.mulDiv64Ceil rLegL oiL rMktL; pure (if q < oiL then q else oiL)
      let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS) else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
      SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 lpL LegOff.rawBasis rLegL'; storeU64 lpS LegOff.rawBasis rLegS'
      if rLegL' == 0 then do storeU8 lpL LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then do storeU8 lpS LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.dLo
  have hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.mLo
  have hLAcc : ACC_MEM_LO.toNat ≤ fLData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.pLo
  have hSAcc : ACC_MEM_LO.toNat ≤ fSData.toNat := UInt64.le_iff_toNat_le.mp hL.l2.pLo
  have hDNW := hL.l1.dHi; have hMNW := hL.l1.mHi; have hLNW := hL.l1.pHi; have hSNW := hL.l2.pHi
  have hLog : SS lo 0 (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_bind0 (ss_loadU64 _ _) fun _ => ss_log64 _ _ _ _ _
  apply ss_bind0 (ss_require _ _); intro _
  apply ss_bind0 (ss_findLegLoop fLData mid 8 0 (by decide)); intro slotL
  apply ss_bind0 (ss_findLegLoop fSData mid 8 0 (by decide)); intro slotS
  intro s v s'' hLo hSp hHi hOk
  obtain ⟨_, a1, ha1, hOk⟩ := bind_ok_elim hOk; have ⟨hSLB, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
  rcases Bool.and_eq_true _ _ |>.mp hSLB with ⟨hLB, hSB⟩
  have hLtL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hLtS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  have hBody1 : SS lo 984 (do
      let lpL := Program.legPtrAt fLData slotL; let lpS := Program.legPtrAt fSData slotS
      Program.requireKeyEq mktKey (lpL + LegOff.market) PErr.marketMismatch; Program.requireKeyEq mktKey (lpS + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpL LegOff.side) == SIDE_LONG && (← loadU8 lpS LegOff.side) == SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotL curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotS curSlot false false
      let oiL ← loadU64 mData MktOff.oiLong; let oiS ← loadU64 mData MktOff.oiShort
      let rLegL ← loadU64 lpL LegOff.rawBasis; let rLegS ← loadU64 lpS LegOff.rawBasis
      let rMktL ← loadU64 mData MktOff.rawBasisLong; let rMktS ← loadU64 mData MktOff.rawBasisShort
      SolanaM.require (qty <= oiL && qty <= oiS && rLegL > 0 && rLegS > 0 && rMktL > 0 && rMktS > 0) PErr.invalidParams
      let capL ← if oiL == rMktL then pure (if rLegL < oiL then rLegL else oiL) else do let q ← Math.mulDiv64Ceil rLegL oiL rMktL; pure (if q < oiL then q else oiL)
      let capS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS) else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
      SolanaM.require (qty <= capL && qty <= capS) PErr.invalidParams
      let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
      SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
      let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
      SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
      let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
      storeU64 lpL LegOff.rawBasis rLegL'; storeU64 lpS LegOff.rawBasis rLegS'
      if rLegL' == 0 then do storeU8 lpL LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      if rLegS' == 0 then do storeU8 lpS LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
      Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
      let markP ← loadU64 mData MktOff.markPrice
      if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
    apply ss_have; apply ss_have; apply ss_bind0 (ss_requireKeyEq _ _ _); intro _; apply ss_bind0 (ss_requireKeyEq _ _ _); intro _
    apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
    apply ss_bind_le (d1 := 56) (d2 := 928) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtL); intro _
    apply ss_bind_le (d1 := 56) (d2 := 872) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtS); intro _
    apply ss_bind0 (ss_loadU64 _ _); intro oiL; apply ss_bind0 (ss_loadU64 _ _); intro oiS
    apply ss_bind0 (ss_loadU64 _ _); intro rLegL; apply ss_bind0 (ss_loadU64 _ _); intro rLegS
    apply ss_bind0 (ss_loadU64 _ _); intro rMktL; apply ss_bind0 (ss_loadU64 _ _); intro rMktS
    apply ss_bind0 (ss_require _ _); intro _
    have hAC : ∀ cL cS : UInt64, SS lo 856 (do
        SolanaM.require (qty <= cL && qty <= cS) PErr.invalidParams
        let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
        SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
        let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
        SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
        let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
        storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis rLegS'
        if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
        Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
        let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun cL cS => by
      apply ss_bind0 (ss_require _ _); intro _
      apply ss_bind_le (d1 := 8) (d2 := 848) (by omega) (ss_proportionalRawRedU64 _ _ _ _); intro redL
      apply ss_bind_le (d1 := 8) (d2 := 840) (by omega) (ss_proportionalRawRedU64 _ _ _ _); intro redS
      apply ss_bind0 (ss_require _ _); intro _; apply ss_have; apply ss_have; apply ss_have; apply ss_have; apply ss_bind0 (ss_require _ _); intro _
      apply ss_bind0 (ss_mkt_u64 MktOff.oiLong hMAcc hMNW); intro _; apply ss_bind0 (ss_mkt_u64 MktOff.oiShort hMAcc hMNW); intro _
      apply ss_bind0 (ss_mkt_u64 MktOff.rawBasisLong hMAcc hMNW); intro _; apply ss_bind0 (ss_mkt_u64 MktOff.rawBasisShort hMAcc hMNW); intro _
      apply ss_bind_le (d1 := 8) (d2 := 832) (by omega) (ss_deriveAdlU64 _ _); intro _; apply ss_bind0 (ss_mkt_u64 MktOff.adlLong hMAcc hMNW); intro _
      apply ss_bind_le (d1 := 8) (d2 := 824) (by omega) (ss_deriveAdlU64 _ _); intro _; apply ss_bind0 (ss_mkt_u64 MktOff.adlShort hMAcc hMNW); intro _
      apply ss_have; apply ss_have
      apply ss_bind0 (ss_leg_u64 hLAcc hLNW hLtL (by decide)); intro _; apply ss_bind0 (ss_leg_u64 hSAcc hSNW hLtS (by decide)); intro _
      have hST : SS lo 320 (do
          Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
          Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
        ss_bind_le (d1 := 40) (d2 := 280) (by omega) (ss_syncLegMargins hLAcc hLNW hLtL) fun _ =>
        ss_bind_le (d1 := 40) (d2 := 240) (by omega) (ss_syncLegMargins hSAcc hSNW hLtS) fun _ =>
        ss_bind_le (d1 := 16) (d2 := 224) (by omega) (ss_applyExecSpread _ hSAcc hLAcc hSNW hLNW) fun _ =>
        ss_bind0 (ss_loadU64 _ _) fun _ =>
        have hFB : SS lo 0 (do Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
          ss_bind0 (ss_freeLegIfEmpty hLAcc hLNW hLtL) fun _ => ss_bind0 (ss_freeLegIfEmpty hSAcc hSNW hLtS) fun _ => hLog
        ss_have (ss_ite (fun _ => ss_ite (fun _ => ss_bind_le (d1 := 192) (d2 := 0) (by omega) (ss_requirePortfolioIm _ _ _) fun _ => hFB)
          (fun _ => ss_bind_le (d1 := 192) (d2 := 0) (by omega) (ss_requirePortfolioIm _ _ _) fun _ => hFB)) fun _ => ss_le (by omega) hFB)
      have hAR : SS lo 320 (do
          if rLegS - redS == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
          Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
          let markP ← loadU64 mData MktOff.markPrice
          if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
        ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hSAcc hSNW hLtS (by decide)) fun _ => ss_bind0 (ss_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => hST) fun _ => hST)
      exact ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hLAcc hLNW hLtL (by decide)) fun _ => ss_bind0 (ss_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => ss_le (by omega) hAR) fun _ => ss_le (by omega) hAR)
    have hACL : ∀ cL : UInt64, SS lo 864 (do
        let cS ← if oiS == rMktS then pure (if rLegS < oiS then rLegS else oiS) else do let q ← Math.mulDiv64Ceil rLegS oiS rMktS; pure (if q < oiS then q else oiS)
        SolanaM.require (qty <= cL && qty <= cS) PErr.invalidParams
        let redL ← Program.proportionalRawRedU64 qty rLegL rMktL oiL; let redS ← Program.proportionalRawRedU64 qty rLegS rMktS oiS
        SolanaM.require (redL > 0 && redS > 0 && rLegL >= redL && rLegS >= redS && rMktL >= redL && rMktS >= redS) PErr.invalidParams
        let oiL' := oiL - qty; let oiS' := oiS - qty; let rMktL' := rMktL - redL; let rMktS' := rMktS - redS
        SolanaM.require (oiL' <= rMktL' && oiS' <= rMktS') PErr.invalidParams
        storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'; storeU64 mData MktOff.rawBasisLong rMktL'; storeU64 mData MktOff.rawBasisShort rMktS'
        storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rMktL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rMktS')
        let rLegL' := rLegL - redL; let rLegS' := rLegS - redS
        storeU64 (Program.legPtrAt fLData slotL) LegOff.rawBasis rLegL'; storeU64 (Program.legPtrAt fSData slotS) LegOff.rawBasis rLegS'
        if rLegL' == 0 then do storeU8 (Program.legPtrAt fLData slotL) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        if rLegS' == 0 then do storeU8 (Program.legPtrAt fSData slotS) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slotL curSlot; Program.syncLegMargins mData fSData slotS curSlot
        Program.applyExecSpread mData fSData fLData qty execPrice (allowWideClose == 0)
        let markP ← loadU64 mData MktOff.markPrice
        if execPrice != 0 && execPrice != markP then if execPrice > markP then Program.requirePortfolioIm fSData freshCtx curSlot else Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotL; Program.freeLegIfEmpty fSData slotS
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun cL =>
      ss_have (ss_ite (fun _ => ss_bind0 (ss_pure _) fun cS => ss_le (by omega) (hAC cL cS))
        fun _ => ss_bind_le (d1 := 8) (d2 := 856) (by omega) (ss_mulDiv64Ceil _ _ _) fun _ => ss_bind0 (ss_pure _) (hAC cL))
    exact ss_have (ss_ite (fun _ => ss_bind0 (ss_pure _) fun cL => ss_le (by omega) (hACL cL))
      fun _ => ss_bind_le (d1 := 8) (d2 := 864) (by omega) (ss_mulDiv64Ceil _ _ _) fun _ => ss_bind0 (ss_pure _) hACL)
  exact hBody1 s v s'' hLo hSp hHi hOk

private theorem ss_tradeCore_mode23 {lo : Nat} {dData mData fLData fSData mktKey qty execPrice freshCtx curSlot mid : Ptr} {mode status : UInt8}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData) :
    SS lo 984 (do
      SolanaM.require (status == STATUS_ACTIVE || status == STATUS_WINDDOWN) PErr.invalidStatus
      if status == STATUS_ACTIVE then Program.checkOracleFresh mData curSlot
      let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData mid 0; SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := Program.legPtrAt fLData slotSell
      Program.requireKeyEq mktKey (lpSell + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpSell LegOff.side) == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKey mid
      let lpBuy := Program.legPtrAt fSData slotBuy; let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
      let rSell ← loadU64 lpSell LegOff.rawBasis; SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
      let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
      SolanaM.require (qty <= capSell) PErr.invalidParams
      let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
      SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
      let rSell' := rSell - rawXfer; storeU64 lpSell LegOff.rawBasis rSell'
      if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotSell curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      if sBuy == SIDE_FLAT then do storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At lpBuy LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
  have hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.dLo
  have hMAcc : ACC_MEM_LO.toNat ≤ mData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.mLo
  have hLAcc : ACC_MEM_LO.toNat ≤ fLData.toNat := UInt64.le_iff_toNat_le.mp hL.l1.pLo
  have hSAcc : ACC_MEM_LO.toNat ≤ fSData.toNat := UInt64.le_iff_toNat_le.mp hL.l2.pLo
  have hDNW := hL.l1.dHi; have hMNW := hL.l1.mHi; have hLNW := hL.l1.pHi; have hSNW := hL.l2.pHi
  have hLog : SS lo 0 (do log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
    ss_bind0 (ss_loadU64 _ _) fun _ => ss_log64 _ _ _ _ _
  apply ss_bind0 (ss_require _ _); intro _
  have hOr2 : SS lo 984 (do
      let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
      let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
      SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
      let slotSell ← Program.findLegLoop fLData mid 0; SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
      let lpSell := Program.legPtrAt fLData slotSell
      Program.requireKeyEq mktKey (lpSell + LegOff.market) PErr.marketMismatch
      SolanaM.require ((← loadU8 lpSell LegOff.side) == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let slotBuy ← Program.findOrAllocLegSlot fSData mktKey mid
      let lpBuy := Program.legPtrAt fSData slotBuy; let sBuy ← loadU8 lpBuy LegOff.side
      SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
      let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
      let rSell ← loadU64 lpSell LegOff.rawBasis; SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
      let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
      SolanaM.require (qty <= capSell) PErr.invalidParams
      let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
      SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
      let rSell' := rSell - rawXfer; storeU64 lpSell LegOff.rawBasis rSell'
      if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fLData slotSell curSlot
      if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
      let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
      if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
      if sBuy == SIDE_FLAT then do storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At lpBuy LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
      if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
      Program.freeLegIfEmpty fLData slotSell
      log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
    apply ss_bind0 (ss_loadU64 _ _); intro oiSide; apply ss_bind0 (ss_loadU64 _ _); intro rMktSide
    apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_findLegLoop fLData mid 8 0 (by decide)); intro slotSell
    intro s v s'' hLo hSp hHi hOk
    obtain ⟨_, a1, ha1, hOk⟩ := bind_ok_elim hOk; have ⟨hSB, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
    have hLtL : slotSell.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
    have hB2 : SS lo 984 (do
        let lpSell := Program.legPtrAt fLData slotSell
        Program.requireKeyEq mktKey (lpSell + LegOff.market) PErr.marketMismatch
        SolanaM.require ((← loadU8 lpSell LegOff.side) == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let slotBuy ← Program.findOrAllocLegSlot fSData mktKey mid
        let lpBuy := Program.legPtrAt fSData slotBuy; let sBuy ← loadU8 lpBuy LegOff.side
        SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
        let _ ← Program.settleAndRefreshLeg dData mData fLData slotSell curSlot false false
        let _ ← Program.settleAndRefreshLeg dData mData fSData slotBuy curSlot false false
        let rSell ← loadU64 lpSell LegOff.rawBasis; SolanaM.require (rSell > 0 && rMktSide > 0) PErr.invalidParams
        let capSell ← if oiSide == rMktSide then pure (if rSell < oiSide then rSell else oiSide) else do let q ← Math.mulDiv64Ceil rSell oiSide rMktSide; pure (if q < oiSide then q else oiSide)
        SolanaM.require (qty <= capSell) PErr.invalidParams
        let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
        SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
        let rSell' := rSell - rawXfer; storeU64 lpSell LegOff.rawBasis rSell'
        if rSell' == 0 then do storeU8 lpSell LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
        Program.syncLegMargins mData fLData slotSell curSlot
        if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
        let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
        if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
        if sBuy == SIDE_FLAT then do storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
        Program.addU64At lpBuy LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
        if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
        Program.freeLegIfEmpty fLData slotSell
        log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
      apply ss_have; apply ss_bind0 (ss_requireKeyEq _ _ _); intro _
      apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_require _ _); intro _
      apply ss_findOrAllocLegSlot_bind hSAcc hSNW; intro slotBuy hLtS
      apply ss_have; apply ss_bind0 (ss_loadU8 _ _); intro sBuy; apply ss_bind0 (ss_require _ _); intro _
      apply ss_bind_le (d1 := 56) (d2 := 928) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hLAcc hDNW hMNW hLNW hLtL); intro _
      apply ss_bind_le (d1 := 56) (d2 := 872) (by omega) (ss_settleAndRefreshLeg hDAcc hMAcc hSAcc hDNW hMNW hSNW hLtS); intro _
      apply ss_bind0 (ss_loadU64 _ _); intro rSell; apply ss_bind0 (ss_require _ _); intro _
      have hAC2 : ∀ capSell : UInt64, SS lo 864 (do
          SolanaM.require (qty <= capSell) PErr.invalidParams
          let rawXfer ← Program.proportionalRawRedU64 qty rSell rMktSide oiSide
          SolanaM.require (rawXfer > 0 && rSell >= rawXfer) PErr.invalidParams
          let rSell' := rSell - rawXfer; storeU64 (Program.legPtrAt fLData slotSell) LegOff.rawBasis rSell'
          if rSell' == 0 then do storeU8 (Program.legPtrAt fLData slotSell) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
          Program.syncLegMargins mData fLData slotSell curSlot
          if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
          let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
          if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
          if sBuy == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
          Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
          if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
          Program.freeLegIfEmpty fLData slotSell
          log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := fun capSell => by
        apply ss_bind0 (ss_require _ _); intro _
        apply ss_bind_le (d1 := 8) (d2 := 856) (by omega) (ss_proportionalRawRedU64 _ _ _ _); intro rawXfer
        apply ss_bind0 (ss_require _ _); intro _; apply ss_have; apply ss_bind0 (ss_leg_u64 hLAcc hLNW hLtL (by decide)); intro _
        have hM2 : SS lo 856 (do
            Program.syncLegMargins mData fLData slotSell curSlot
            if mode == 2 then Program.applyExecSpread mData fSData fLData qty execPrice else Program.applyExecSpread mData fLData fSData qty execPrice
            let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
            if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
            if sBuy == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
            Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
            if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
            Program.freeLegIfEmpty fLData slotSell
            log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
          apply ss_bind_le (d1 := 40) (d2 := 816) (by omega) (ss_syncLegMargins hLAcc hLNW hLtL); intro _
          have hAS : SS lo 800 (do
              let markP ← loadU64 mData MktOff.markPrice; let fee ← Program.computeMarginReq qty markP (← loadU64 mData MktOff.tradeFeeBps)
              if fee > 0 then do let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds; storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee; Program.updatePremiumEwma mData qty execPrice markP oiSide fee
              if sBuy == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) := by
            apply ss_bind0 (ss_loadU64 _ _); intro markP; apply ss_bind0 (ss_loadU64 _ _); intro _
            apply ss_bind_le (d1 := 16) (d2 := 784) (by omega) (ss_computeMarginReq _ _ _); intro _
            have hAB : SS lo 440 (do
                Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
              ss_bind0 (ss_leg_add hSAcc hSNW hLtS (by decide)) fun _ =>
              ss_bind_le (d1 := 40) (d2 := 400) (by omega) (ss_syncLegMargins hSAcc hSNW hLtS) fun _ =>
              ss_bind_le (d1 := 192) (d2 := 208) (by omega) (ss_requirePortfolioIm _ _ _) fun _ =>
              have hFL : SS lo 0 (do Program.freeLegIfEmpty fLData slotSell; log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
                ss_bind0 (ss_freeLegIfEmpty hLAcc hLNW hLtL) fun _ => hLog
              ss_have (ss_ite (fun _ => ss_have (ss_ite (fun _ => ss_le (by omega) (ss_bind_r0 (ss_requirePortfolioIm _ _ _) fun _ => hFL)) fun _ => ss_le (by omega) hFL)) fun _ => ss_le (by omega) hFL)
            have hAF : SS lo 440 (do
                if sBuy == SIDE_FLAT then do storeU8 (Program.legPtrAt fSData slotBuy) LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT); storeU64 (Program.legPtrAt fSData slotBuy) LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort)); Program.addU64At mData MktOff.activeLegs 1
                Program.addU64At (Program.legPtrAt fSData slotBuy) LegOff.rawBasis rawXfer; Program.syncLegMargins mData fSData slotBuy curSlot; Program.requirePortfolioIm fSData freshCtx curSlot
                if execPrice != 0 && execPrice != markP then let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP); if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
                Program.freeLegIfEmpty fLData slotSell
                log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) :=
              ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hSAcc hSNW hLtS (by decide)) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_leg_u64 hSAcc hSNW hLtS (by decide)) fun _ => ss_bind0 (ss_mkt_add MktOff.activeLegs hMAcc hMNW) fun _ => hAB) fun _ => hAB)
            exact ss_have (ss_ite (fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_bind0 (ss_require _ _) fun _ =>
              ss_bind0 (ss_pfl_u64 PflOff.capital hSAcc hSNW) fun _ => ss_bind_le (d1 := 8) (d2 := 776) (by omega) (ss_creditTradeFee hDAcc hMAcc hDNW hMNW) fun _ =>
              ss_bind_le (d1 := 24) (d2 := 752) (by omega) (ss_updatePremiumEwma hMAcc hMNW) fun _ => ss_le (by omega) hAF) fun _ => ss_le (by omega) hAF)
          exact ss_have (ss_ite (fun _ => ss_bind_le (d1 := 16) (d2 := 800) (by omega) (ss_applyExecSpread true hSAcc hLAcc hSNW hLNW) fun _ => hAS)
            fun _ => ss_bind_le (d1 := 16) (d2 := 800) (by omega) (ss_applyExecSpread true hLAcc hSAcc hLNW hSNW) fun _ => hAS)
        exact ss_have (ss_ite (fun _ => ss_bind0 (ss_leg_u8 hLAcc hLNW hLtL (by decide)) fun _ => ss_bind0 (ss_mkt_sub MktOff.activeLegs hMAcc hMNW) fun _ => hM2) fun _ => hM2)
      exact ss_have (ss_ite (fun _ => ss_bind0 (ss_pure _) fun cs => ss_le (by omega) (hAC2 cs))
        fun _ => ss_bind_le (d1 := 8) (d2 := 864) (by omega) (ss_mulDiv64Ceil _ _ _) fun _ => ss_bind0 (ss_pure _) hAC2)
    exact hB2 s v s'' hLo hSp hHi hOk
  exact ss_have (ss_ite (fun _ => ss_bind0 (ss_checkOracleFresh _ _) fun _ => hOr2) fun _ => hOr2)

private theorem ss_tradeCore {lo : Nat} {dData mData fLData fSData argsPtr : Ptr}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData) :
    SS lo 1024 (Program.tradeCore dData mData fLData fSData argsPtr) := by
  unfold Program.tradeCore
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU8 _ _); intro _
  apply ss_bind0 (ss_loadU8 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _; apply ss_bind0 (ss_loadU64 _ _); intro _
  apply ss_bind0 (ss_require _ _); intro _; apply ss_bind0 (ss_loadU8 _ _); intro _
  apply ss_bind_le (d1 := 40) (d2 := 984) (by omega) ss_getClockSlot; intro _
  apply ss_bind0 (ss_loadU64 _ _); intro _
  exact ss_have (ss_ite (fun _ => ss_tradeCore_mode0 hL) fun _ =>
    ss_ite (fun _ => ss_tradeCore_mode1 hL) fun _ =>
    ss_ite (fun _ => ss_tradeCore_mode23 hL) fun _ =>
      ss_le (by omega) (ss_bind0 (ss_fail _) fun _ => ss_bind0 (ss_loadU64 _ _) fun _ => ss_log64 _ _ _ _ _))

/-- **Compiled `Program.tradeNettedCore` Other-Leg Isolation**:
    Mode 4 auto-netted trade (up to 3 sequential `tradeCore` sub-steps) preserves ALL 104 bytes of
    every active leg `slotB` belonging to a DIFFERENT market (`leg[slotB].market ≠ mktKey`),
    ALL bytes outside `{dData, mData, fBData, fSData}`, AND all stack memory `[s.stackSp, ACC_MEM_LO)`! -/
private theorem tradeNettedCore_preserves_other_leg
    {dData mData fBData fSData argsPtr pData slotB : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fBData fSData)
    (hSpLo : 3200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSlotB : slotB.toNat < MAX_LEGS.toNat)
    (hP : pData = fBData ∨ pData = fSData)
    (hActB : s.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0)
    (hMkNe : LeanSVM.Verify.readPubkey s (Program.legPtrAt pData slotB + LegOff.market) ≠
             LeanSVM.Verify.readPubkey s (s.readU64 argsPtr))
    (hMkKeyBnd : ACC_MEM_LO.toNat ≤ (s.readU64 argsPtr).toNat ∧ (s.readU64 argsPtr).toNat + 32 < 2 ^ 64 ∧
      (∀ x, inSpanNat (s.readU64 argsPtr) 32 x →
        ¬ inSpanNat dData DexOff.size.toNat x ∧ ¬ inSpanNat mData MktOff.size.toNat x ∧
        ¬ inSpanNat fBData PflOff.size.toNat x ∧ ¬ inSpanNat fSData PflOff.size.toNat x))
    (hCall : Program.tradeNettedCore dData mData fBData fSData argsPtr s = .ok () s') :
    (∀ x : UInt64, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
    (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := by
  have hPflNW : pData.toNat + PflOff.size.toNat < 2 ^ 64 := hP.elim (fun h => h ▸ hL.l1.pHi) (fun h => h ▸ hL.l2.pHi)
  have hPflLo : ACC_MEM_LO.toNat ≤ pData.toNat := hP.elim (fun h => h ▸ UInt64.le_iff_toNat_le.mp hL.l1.pLo) (fun h => h ▸ UInt64.le_iff_toNat_le.mp hL.l2.pLo)
  have hLpBNat := legPtrAt_toNat hPflNW hSlotB
  have hBLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt pData slotB).toNat := by rw [hLpBNat]; unfold legByteOff; omega
  have hBNW := legPtrAt_nw hPflNW hSlotB
  have hMkOff := u64_add_nw (a := Program.legPtrAt pData slotB) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
  have hLoEq : ACC_MEM_LO.toNat = 0x400000000 := rfl; have hHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl
  unfold Program.tradeNettedCore at hCall
  obtain ⟨mktKeyPtr, s1, h1, k⟩ := bind_ok_elim hCall; have ⟨hMkE, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  rw [show argsPtr + 0 = argsPtr from u64_add_0 argsPtr] at hMkE; subst hMkE
  obtain ⟨awc, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨qty, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
  obtain ⟨execP, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  obtain ⟨fCtx, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h6; subst s6
  obtain ⟨mid, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h7; subst s7
  obtain ⟨cB, s8, h8, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe8, hDr8, hM8⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fBData mid SIDE_SHORT).2 s cB s8 (by omega) hSpHi h8
  have ⟨_, _, hS8⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fBData mid SIDE_SHORT s cB s8 (by omega) (Nat.le_refl _) hSpHi h8
  obtain ⟨cS, s9, h9, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe9, hDr9, hM9⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fSData mid SIDE_LONG).2 s8 cS s9 (by omega) (by omega) h9
  have ⟨_, _, hS9⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fSData mid SIDE_LONG s8 cS s9 (by omega) (by omega) hSpHi h9
  obtain ⟨subArgs, s10, h10, k⟩ := bind_ok_elim k
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hS10 : subArgs = s10.stackSp ∧ s10.stackSp.toNat = s9.stackSp.toNat - 40 ∧ s10.mem = s9.mem := by
    unfold stackAlloc rawStackAlloc at h10; dsimp only at h10; cases h10
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl40]; omega), hAl40], rfl⟩
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have hs11 := UserSecurity.storeU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have hs12 := UserSecurity.storeU64_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have hs13 := UserSecurity.storeU64_ok_pure h13
  have hSubNat : subArgs.toNat = s9.stackSp.toNat - 40 := by rw [hS10.1, hS10.2.1]
  have hSubSp13 : s13.stackSp = subArgs := by rw [hs13]; exact hS10.1.symm
  have hSub0_13 : s13.readU64 subArgs = s.readU64 argsPtr := by
    rw [hs13]
    let s11' := s10.writeU64 (subArgs + 0) (s.readU64 argsPtr)
    let s12' := s11'.writeU64 (subArgs + 24) execP
    have h32n : (32 : UInt64).toNat = 32 := rfl; have h24n : (24 : UInt64).toNat = 24 := rfl; have h8n : (8 : UInt64).toNat = 8 := rfl
    have h1 : (s12'.writeU64 (subArgs + 32) fCtx).readU64 subArgs = s12'.readU64 subArgs :=
      readU64_eq_of_memEqRange (a := subArgs) (by omega) fun x hx =>
        UserSecurity.mem_writeU64_outside_pure s12' (subArgs + 32) x fCtx (by rw [u64_add_nw (by omega)]; omega)
          (fun hin => by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hin; omega)
    have h2 : s12'.readU64 subArgs = s11'.readU64 subArgs :=
      readU64_eq_of_memEqRange (a := subArgs) (by omega) fun x hx =>
        UserSecurity.mem_writeU64_outside_pure s11' (subArgs + 24) x execP (by rw [u64_add_nw (by omega)]; omega)
          (fun hin => by unfold inSpan at hx; rw [u64_add_nw (by omega)] at hin; omega)
    change (s12'.writeU64 (subArgs + 32) fCtx).readU64 subArgs = s.readU64 argsPtr
    rw [h1, h2]; dsimp only [s11']; rw [show subArgs + 0 = subArgs from u64_add_0 subArgs, UserSecurity.readU64_writeU64_same_pure]
  have hWrSub : ∀ (st : SvmState) (off v : UInt64), off.toNat ≤ 32 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (st.writeU64 (subArgs + off) v).mem x = st.mem x) ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → (st.writeU64 (subArgs + off) v).mem x = st.mem x) ∧
      (8 ≤ off.toNat → (st.writeU64 (subArgs + off) v).readU64 subArgs = st.readU64 subArgs) := fun st off v ho => by
    have ha := u64_add_nw (a := subArgs) (b := off) (by omega)
    exact ⟨fun x hx => UserSecurity.mem_writeU64_outside_pure st _ x v (by omega) (fun hin => by omega),
           fun x hx => UserSecurity.mem_writeU64_outside_pure st _ x v (by omega) (fun hin => by omega),
           fun h8 => readU64_eq_of_memEqRange (by omega) fun x hx =>
             UserSecurity.mem_writeU64_outside_pure st _ x v (by omega) (fun hin => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
  have hWrSub8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), 8 ≤ off.toNat → off.toNat ≤ 32 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (st.writeU8 (subArgs + off) v).mem x = st.mem x) ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → (st.writeU8 (subArgs + off) v).mem x = st.mem x) ∧
      (st.writeU8 (subArgs + off) v).readU64 subArgs = st.readU64 subArgs := fun st off v h8 ho => by
    have ha := u64_add_nw (a := subArgs) (b := off) (by omega)
    exact ⟨fun x hx => mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hin; rw [ha] at hin; have : (1 : UInt64).toNat = 1 := rfl; omega),
           fun x hx => mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hin; rw [ha] at hin; have : (1 : UInt64).toNat = 1 := rfl; omega),
           readU64_eq_of_memEqRange (a := subArgs) (by omega) fun x hx => mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hx hin; rw [ha] at hin; have : (8 : UInt64).toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩
  let Good (st : SvmState) (drop : Nat) : Prop :=
    (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → st.mem x = s.mem x) ∧
    (∀ x, inSpanNat pData 4 x → st.mem x = s.mem x) ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → st.mem x = s.mem x) ∧
    st.readU64 subArgs = s.readU64 argsPtr ∧
    st.stackSp.toNat ≤ subArgs.toNat ∧ s.stackSp.toNat ≤ st.stackSp.toNat + drop ∧
    (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → st.mem x = s.mem x)
  have hGood13 : Good s13 56 := by
    have hAcc13 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s13.mem x = s.mem x := fun x hx => by
      rw [hs13, (hWrSub _ 32 fCtx (by decide)).1 x hx, (hWrSub _ 24 execP (by decide)).1 x hx, (hWrSub _ 0 _ (by decide)).1 x hx, hS10.2.2, hM9 x hx id, hM8 x hx id]
    exact ⟨fun x hx => hAcc13 x (by unfold inSpanNat at hx; omega), fun x hx => hAcc13 x (by unfold inSpanNat at hx; omega), fun x hx _ _ _ _ => hAcc13 x hx, hSub0_13,
      by rw [hSubSp13]; exact Nat.le_refl _, by rw [hSubSp13]; omega,
      fun x hx1 hx2 => by rw [hs13, (hWrSub _ 32 fCtx (by decide)).2.1 x hx1, (hWrSub _ 24 execP (by decide)).2.1 x hx1, (hWrSub _ 0 _ (by decide)).2.1 x hx1, hS10.2.2, hS9 x hx1 hx2, hS8 x hx1 hx2]⟩
  have hStepTc : ∀ (sw : Bool) {st st' : SvmState} {drop : Nat}, drop + 1024 ≤ 3200 → Good st drop →
      Program.tradeCore dData mData (if sw then fSData else fBData) (if sw then fBData else fSData) subArgs st = .ok () st' →
      Good st' (drop + 1024) := fun sw {st st' drop} hD hG hTc => by
    obtain ⟨hLegT, hMagT, hOutT, hSub0, hSpHiT, hSpDrT, hStkT⟩ := hG
    have hL' : UserSecurity.ValidLayout2 dData mData (if sw then fSData else fBData) (if sw then fBData else fSData) := by cases sw; exact hL; exact hL.swap
    have hP' : pData = (if sw then fSData else fBData) ∨ pData = (if sw then fBData else fSData) := by cases sw; exact hP; exact hP.symm
    have hMkBnd' : ACC_MEM_LO.toNat ≤ (st.readU64 subArgs).toNat ∧ (st.readU64 subArgs).toNat + 32 < 2 ^ 64 ∧
        (∀ x, inSpanNat (st.readU64 subArgs) 32 x → ¬ inSpanNat (if sw then fSData else fBData) PflOff.size.toNat x ∧ ¬ inSpanNat (if sw then fBData else fSData) PflOff.size.toNat x) := by
      rw [hSub0]; cases sw; exact ⟨hMkKeyBnd.1, hMkKeyBnd.2.1, fun x hx => ⟨(hMkKeyBnd.2.2 x hx).2.2.1, (hMkKeyBnd.2.2 x hx).2.2.2⟩⟩
      exact ⟨hMkKeyBnd.1, hMkKeyBnd.2.1, fun x hx => ⟨(hMkKeyBnd.2.2 x hx).2.2.2, (hMkKeyBnd.2.2 x hx).2.2.1⟩⟩
    have hActT : st.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 := by
      change st.mem _ ≠ 0; rwa [hLegT _ ⟨by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; exact Nat.le_refl _, by rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0]; have : PflOff.legStride.toNat = 104 := rfl; omega⟩]
    have hMkNeT : LeanSVM.Verify.readPubkey st (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey st (st.readU64 subArgs) := by
      rw [hSub0]
      have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := st) (s2 := s) (by rw [hMkOff]; omega) (by rw [hMkOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
        (fun x _ hx => hLegT x ⟨by unfold inSpanNat at hx; rw [hMkOff] at hx; omega, by unfold inSpanNat at hx; rw [hMkOff] at hx; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega⟩)
      have h2 := ChainLift.readPubkey_eq_of_mem_agree (s1 := st) (s2 := s) hMkKeyBnd.1 hMkKeyBnd.2.1
        (fun x hx1 hx2 => let hB := hMkKeyBnd.2.2 x hx2; hOutT x hx1 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2)
      rwa [h1, h2]
    have ⟨hLegOut, hMagOut, hOutTc, _, _⟩ := tradeCore_preserves_other_leg hL' (by omega) (by omega) hSlotB hP' hActT hMkNeT hMkBnd' hTc
    have ⟨hLeS, hDrS, hStkS⟩ := ss_tradeCore (lo := subArgs.toNat) hL' st () st' (by omega) hSpHiT (by omega) hTc
    refine ⟨fun x hx => (hLegOut x hx).trans (hLegT x hx), fun x hx => (hMagOut x hx).trans (hMagT x hx), fun x hx hd hm hb hs => ?_, ?_, by omega, by omega,
            fun x hx1 hx2 => (hStkS x (by omega) hx2).trans (hStkT x hx1 hx2)⟩
    · have hOut' : st'.mem x = st.mem x := by cases sw; exact hOutTc x hx hd hm hb hs; exact hOutTc x hx hd hm hs hb
      exact hOut'.trans (hOutT x hx hd hm hb hs)
    · rw [← hSub0]; exact readU64_eq_of_memEqRange (by omega) fun x hx => hStkS x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hStep3 : ∀ (a0 : SvmState) (rem2 : UInt64), Good a0 2120 →
      (if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fBData fSData subArgs else pure ()) a0 = .ok () s' →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := fun a0 rem2 hG0 h3 => by
    by_cases hr2 : rem2 > 0
    · simp only [hr2, ↓reduceIte] at h3
      obtain ⟨_, a1, h1', k1'⟩ := bind_ok_elim h3; have hs1' := UserSecurity.storeU64_ok_pure h1'; subst a1
      obtain ⟨_, a2, h2', k2'⟩ := bind_ok_elim k1'; have hs2' := UserSecurity.storeU64_ok_pure h2'
      have hG2 : Good a2 2120 := by
        rw [hs2']; exact ⟨fun x hx => ((hWrSub _ 16 rem2 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 0 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hG0.1 x hx)),
          fun x hx => ((hWrSub _ 16 rem2 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 0 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hG0.2.1 x hx)),
          fun x hx hd hm hb hs => ((hWrSub _ 16 rem2 (by decide)).1 x hx).trans (((hWrSub _ 8 0 (by decide)).1 x hx).trans (hG0.2.2.1 x hx hd hm hb hs)),
          ((hWrSub _ 16 rem2 (by decide)).2.2 (by decide)).trans (((hWrSub _ 8 0 (by decide)).2.2 (by decide)).trans hG0.2.2.2.1),
          hG0.2.2.2.2.1, hG0.2.2.2.2.2.1,
          fun x hx1 hx2 => ((hWrSub _ 16 rem2 (by decide)).2.1 x hx1).trans (((hWrSub _ 8 0 (by decide)).2.1 x hx1).trans (hG0.2.2.2.2.2.2 x hx1 hx2))⟩
      have hGF := hStepTc false (by omega) hG2 k2'
      exact ⟨hGF.1, hGF.2.1, hGF.2.2.1, by have := hGF.2.2.2.2.1; omega, by have := hGF.2.2.2.2.2.1; omega, hGF.2.2.2.2.2.2⟩
    · simp only [hr2, ↓reduceIte] at h3; cases h3
      exact ⟨hG0.1, hG0.2.1, hG0.2.2.1, by have := hG0.2.2.2.2.1; omega, by have := hG0.2.2.2.2.2.1; omega, hG0.2.2.2.2.2.2⟩
  have hStep2 : ∀ (b0 : SvmState), Good b0 1080 →
      (do let rem1 := qty - (if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS))
          let rem2 ← if rem1 > 0 then do
              let remS ← Program.legCloseCapU64 mData fSData mid SIDE_LONG
              let remB ← Program.legCloseCapU64 mData fBData mid SIDE_SHORT
              if remS > 0 then do
                let cHo := if rem1 < remS then rem1 else remS
                storeU64 subArgs 8 2; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fSData fBData subArgs; pure (rem1 - cHo)
              else if remB > 0 then do
                let cHo := if rem1 < remB then rem1 else remB
                storeU64 subArgs 8 3; storeU64 subArgs 16 cHo; Program.tradeCore dData mData fBData fSData subArgs; pure (rem1 - cHo)
              else pure rem1
            else pure rem1
          if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fBData fSData subArgs) b0 = .ok () s' →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat pData 4 x → s'.mem x = s.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := fun b0 hG0 h2 => by
    let rem1 := qty - (if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS))
    by_cases hr1 : rem1 > 0
    · simp only [rem1] at hr1; simp only [hr1, ↓reduceIte] at h2
      obtain ⟨remS, b1, hb1, h2⟩ := bind_ok_elim h2
      have ⟨_, _, hLe1, hDr1, hM1⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fSData mid SIDE_LONG).2 b0 remS b1 (by have := hG0.2.2.2.2.2.1; omega) (by have := hG0.2.2.2.2.1; omega) hb1
      have ⟨_, _, hS1⟩ := ss_legCloseCapU64 (lo := subArgs.toNat) mData fSData mid SIDE_LONG b0 remS b1 (by have := hG0.2.2.2.2.2.1; omega) hG0.2.2.2.2.1 (by omega) hb1
      obtain ⟨remB, b2, hb2, h2⟩ := bind_ok_elim h2
      have ⟨_, _, hLe2, hDr2, hM2⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fBData mid SIDE_SHORT).2 b1 remB b2 (by have := hG0.2.2.2.2.2.1; omega) (by have := hG0.2.2.2.2.1; omega) hb2
      have ⟨_, _, hS2⟩ := ss_legCloseCapU64 (lo := subArgs.toNat) mData fBData mid SIDE_SHORT b1 remB b2 (by have := hG0.2.2.2.2.2.1; omega) (by have := hG0.2.2.2.2.1; omega) (by omega) hb2
      have hGb2 : Good b2 1096 := ⟨fun x hx => (hM2 x (by unfold inSpanNat at hx; omega) id).trans ((hM1 x (by unfold inSpanNat at hx; omega) id).trans (hG0.1 x hx)),
        fun x hx => (hM2 x (by unfold inSpanNat at hx; omega) id).trans ((hM1 x (by unfold inSpanNat at hx; omega) id).trans (hG0.2.1 x hx)),
        fun x hx hd hm hb hs => (hM2 x hx id).trans ((hM1 x hx id).trans (hG0.2.2.1 x hx hd hm hb hs)),
        by rw [← hG0.2.2.2.1]; exact readU64_eq_of_memEqRange (by omega) fun x hx => (hS2 x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)).trans (hS1 x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)),
        by have := hG0.2.2.2.2.1; omega, by have := hG0.2.2.2.2.2.1; omega,
        fun x hx1 hx2 => (hS2 x (by omega) hx2).trans ((hS1 x (by omega) hx2).trans (hG0.2.2.2.2.2.2 x hx1 hx2))⟩
      by_cases hRS : remS > 0
      · simp only [hRS, ↓reduceIte] at h2
        obtain ⟨_, c1, hc1, h2⟩ := bind_ok_elim h2; have hsc1 := UserSecurity.storeU64_ok_pure hc1; subst c1
        obtain ⟨_, c2, hc2, h2⟩ := bind_ok_elim h2; have hsc2 := UserSecurity.storeU64_ok_pure hc2
        obtain ⟨_, c3, hc3, h2⟩ := bind_ok_elim h2
        have hGc2 : Good c2 1096 := by
          rw [hsc2]; exact ⟨fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 2 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGb2.1 x hx)),
            fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 2 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGb2.2.1 x hx)),
            fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub _ 8 2 (by decide)).1 x hx).trans (hGb2.2.2.1 x hx hd hm hb hs)),
            ((hWrSub _ 16 _ (by decide)).2.2 (by decide)).trans (((hWrSub _ 8 2 (by decide)).2.2 (by decide)).trans hGb2.2.2.2.1),
            hGb2.2.2.2.2.1, hGb2.2.2.2.2.2.1,
            fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2.1 x hx1).trans (((hWrSub _ 8 2 (by decide)).2.1 x hx1).trans (hGb2.2.2.2.2.2.2 x hx1 hx2))⟩
        exact hStep3 c3 _ (hStepTc true (by omega) hGc2 hc3) h2
      · simp only [hRS, ↓reduceIte] at h2
        by_cases hRB : remB > 0
        · simp only [hRB, ↓reduceIte] at h2
          obtain ⟨_, c1, hc1, h2⟩ := bind_ok_elim h2; have hsc1 := UserSecurity.storeU64_ok_pure hc1; subst c1
          obtain ⟨_, c2, hc2, h2⟩ := bind_ok_elim h2; have hsc2 := UserSecurity.storeU64_ok_pure hc2
          obtain ⟨_, c3, hc3, h2⟩ := bind_ok_elim h2
          have hGc2 : Good c2 1096 := by
            rw [hsc2]; exact ⟨fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 3 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGb2.1 x hx)),
              fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 3 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGb2.2.1 x hx)),
              fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub _ 8 3 (by decide)).1 x hx).trans (hGb2.2.2.1 x hx hd hm hb hs)),
              ((hWrSub _ 16 _ (by decide)).2.2 (by decide)).trans (((hWrSub _ 8 3 (by decide)).2.2 (by decide)).trans hGb2.2.2.2.1),
              hGb2.2.2.2.2.1, hGb2.2.2.2.2.2.1,
              fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2.1 x hx1).trans (((hWrSub _ 8 3 (by decide)).2.1 x hx1).trans (hGb2.2.2.2.2.2.2 x hx1 hx2))⟩
          exact hStep3 c3 _ (hStepTc false (by omega) hGc2 hc3) h2
        · simp only [hRB, ↓reduceIte] at h2
          exact hStep3 b2 _ ⟨hGb2.1, hGb2.2.1, hGb2.2.2.1, hGb2.2.2.2.1, hGb2.2.2.2.2.1, by have := hGb2.2.2.2.2.2.1; omega, hGb2.2.2.2.2.2.2⟩ h2
    · simp only [rem1] at hr1; simp only [hr1, ↓reduceIte] at h2
      exact hStep3 b0 _ ⟨hG0.1, hG0.2.1, hG0.2.2.1, hG0.2.2.2.1, hG0.2.2.2.2.1, by have := hG0.2.2.2.2.2.1; omega, hG0.2.2.2.2.2.2⟩ h2
  let cBoth := if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS)
  by_cases hcB : cBoth > 0
  · simp only [cBoth] at hcB; simp only [hcB, ↓reduceIte] at k
    obtain ⟨_, a1, h1', k⟩ := bind_ok_elim k; have hs1' := UserSecurity.storeU64_ok_pure h1'; subst a1
    obtain ⟨_, a2, h2', k⟩ := bind_ok_elim k; have hs2' := UserSecurity.storeU8_ok_pure h2'; subst a2
    obtain ⟨_, a3, h3', k⟩ := bind_ok_elim k; have hs3' := UserSecurity.storeU64_ok_pure h3'
    obtain ⟨_, a4, h4', k⟩ := bind_ok_elim k
    have hGa3 : Good a3 56 := by
      rw [hs3']; exact ⟨fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub8 _ 9 awc (by decide) (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 1 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGood13.1 x hx))),
        fun x hx => ((hWrSub _ 16 _ (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub8 _ 9 awc (by decide) (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (((hWrSub _ 8 1 (by decide)).1 x (by unfold inSpanNat at hx; omega)).trans (hGood13.2.1 x hx))),
        fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub8 _ 9 awc (by decide) (by decide)).1 x hx).trans (((hWrSub _ 8 1 (by decide)).1 x hx).trans (hGood13.2.2.1 x hx hd hm hb hs))),
        ((hWrSub _ 16 _ (by decide)).2.2 (by decide)).trans (((hWrSub8 _ 9 awc (by decide) (by decide)).2.2).trans (((hWrSub _ 8 1 (by decide)).2.2 (by decide)).trans hGood13.2.2.2.1)),
        hGood13.2.2.2.2.1, hGood13.2.2.2.2.2.1,
        fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2.1 x hx1).trans (((hWrSub8 _ 9 awc (by decide) (by decide)).2.1 x hx1).trans (((hWrSub _ 8 1 (by decide)).2.1 x hx1).trans (hGood13.2.2.2.2.2.2 x hx1 hx2)))⟩
    exact hStep2 a4 (hStepTc true (by omega) hGa3 h4') k
  · simp only [cBoth] at hcB; simp only [hcB, ↓reduceIte] at k
    exact hStep2 s13 ⟨hGood13.1, hGood13.2.1, hGood13.2.2.1, hGood13.2.2.2.1, hGood13.2.2.2.2.1, by have := hGood13.2.2.2.2.2.1; omega, hGood13.2.2.2.2.2.2⟩ k

/-! ===========================================================================
    SECTION 2: P3 — COMPILED PRICE SPEED LIMIT & `≥ k` SLOTS SURVIVAL COROLLARY
    =========================================================================== -/

/-- **P3 PART 1 (`p3_compiled_handleUpdateOracle_speed_limit`)**:
    Directly on compiled `Program.handleUpdateOracle input s = .ok () s'`:
    1. Requires `oracleAuth` signer matching `mData + MktOff.oracleAuth`, `status = STATUS_ACTIVE`,
       and strictly advancing slot (`lastOracleSlot < s.slot`).
    2. Whenever the market is non-empty (`oiLong > 0 ∨ oiShort > 0 ∨ rawBasisLong > 0 ∨ rawBasisShort > 0`),
       enforces `|newPrice - oldPrice| ≤ ⌊oldPrice * effMaxMove / BPS_DEN⌋`, where `effMaxMove = maxMoveBps / 2`
       on consecutive slots (`s.slot = lastSlot + 1 ∧ maxMoveBps > 1`) and `≤ maxMoveBps` always! -/
theorem p3_compiled_handleUpdateOracle_speed_limit
    {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : Program.handleUpdateOracle input s = .ok () s') :
    ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
      s.mem (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
      UserSecurity.readPubkey s (AccountView.keyPtr oracleAuth) =
        UserSecurity.readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
      (UserSecurity.ValidAccBuf mkt MktOff.size →
        let mData := AccountView.dataPtr mkt
        let oldPrice := s.readU64 (mData + MktOff.markPrice)
        let newPrice := s'.readU64 (mData + MktOff.markPrice)
        let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
        let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
        let effMaxMove := if s.slot == lastSlot + 1 && maxMoveBps > 1 then maxMoveBps >>> 1 else maxMoveBps
        lastSlot.toNat < s.slot.toNat ∧
        0 < newPrice.toNat ∧ newPrice.toNat ≤ MAX_PRICE.toNat ∧
        s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot ∧
        ((0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
          0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat ∧
          natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat))) := by
  unfold Program.handleUpdateOracle at h
  obtain ⟨⟨mkt, oracleAuth, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim h; have _ := UserSecurity.parseStrict2_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, hSig⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, hAuth⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  refine ⟨mkt, oracleAuth, ix, progId, h0, hSig, hAuth, fun hMBuf => ?_⟩
  let mData := AccountView.dataPtr mkt
  have hMD := UserSecurity.validAccBuf_dataPtr hMBuf
  obtain ⟨curSlot, s8, h8, k⟩ := bind_ok_elim k
  have ⟨hU8, hCurEq⟩ := UserSecurity.getClockSlot_ok_accUnchanged (by omega) hSpHi h8; subst hCurEq
  have hsp8 := UserSecurity.stack_drop_getClockSlot (by omega) h8
  obtain ⟨lastSlot, s9, h9, k⟩ := bind_ok_elim k; have ⟨hLsEq, _⟩ := UserSecurity.loadU64_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨hGtB, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  obtain ⟨newPrice, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨fundSign, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨fundE6, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨hNpB, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  obtain ⟨oldPrice, s15, h15, k⟩ := bind_ok_elim k; have ⟨hOpEq, _⟩ := UserSecurity.loadU64_ok_pure h15; subst s15
  obtain ⟨oiL, s16, h16, k⟩ := bind_ok_elim k; have ⟨hOiLEq, _⟩ := UserSecurity.loadU64_ok_pure h16; subst s16
  obtain ⟨oiS, s17, h17, k⟩ := bind_ok_elim k; have ⟨hOiSEq, _⟩ := UserSecurity.loadU64_ok_pure h17; subst s17
  obtain ⟨rL, s18, h18, k⟩ := bind_ok_elim k; have ⟨hRLEq, _⟩ := UserSecurity.loadU64_ok_pure h18; subst s18
  obtain ⟨rS, s19, h19, k⟩ := bind_ok_elim k; have ⟨hRSEq, _⟩ := UserSecurity.loadU64_ok_pure h19; subst s19
  have hmLo : ACC_MEM_LO.toNat ≤ mData.toNat := UInt64.le_iff_toNat_le.mp hMD.2.1
  have hm416 : mData.toNat + 416 < 2 ^ 64 := hMD.2.2
  have hReadS8 : ∀ off : UInt64, off.toNat + 8 ≤ MktOff.size.toNat →
      s8.readU64 (mData + off) = s.readU64 (mData + off) := fun off hfit =>
    readU64_eq_of_span hMD.2.2 hfit fun x hx => hU8.memAbove x (by unfold inSpanNat at hx; dsimp only [mData] at hx hmLo; omega)
  have hLsS : lastSlot = s.readU64 (mData + MktOff.lastOracleSlot) := hLsEq.trans (hReadS8 _ (by decide))
  have hOpS : oldPrice = s.readU64 (mData + MktOff.markPrice) := hOpEq.trans (hReadS8 _ (by decide))
  have hOiLS : oiL = s.readU64 (mData + MktOff.oiLong) := hOiLEq.trans (hReadS8 _ (by decide))
  have hOiSS : oiS = s.readU64 (mData + MktOff.oiShort) := hOiSEq.trans (hReadS8 _ (by decide))
  have hRLS : rL = s.readU64 (mData + MktOff.rawBasisLong) := hRLEq.trans (hReadS8 _ (by decide))
  have hRSS : rS = s.readU64 (mData + MktOff.rawBasisShort) := hRSEq.trans (hReadS8 _ (by decide))
  have hSlotLt : (s.readU64 (mData + MktOff.lastOracleSlot)).toNat < s.slot.toNat := by
    rw [← hLsS]; exact UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hGtB)
  rcases Bool.and_eq_true _ _ |>.mp hNpB with ⟨hNpPosB, hNpMaxB⟩
  have hNpPos : 0 < newPrice.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hNpPosB)
  have hNpMax : newPrice.toNat ≤ MAX_PRICE.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNpMaxB)
  have hFinalStore : ∀ (sF : SvmState) (efs : UInt8) (efe : UInt64),
      (do storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot s.slot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sF = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
    intro sF efs efe hT
    obtain ⟨_, sG, hG, kG⟩ := bind_ok_elim hT; have hsG := UserSecurity.storeU64_ok_pure hG
    obtain ⟨_, sH, hH, kH⟩ := bind_ok_elim kG; have hsH := UserSecurity.storeU64_ok_pure hH
    obtain ⟨_, sI, hI, kI⟩ := bind_ok_elim kH; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hI; subst sI
    have hLogEq : s'.mem = sH.mem := by unfold log64 sysLog64 at kI; injection kI with _ hs'; rw [← hs']
    have hMpNW := u64_add_nw (a := mData) (b := MktOff.markPrice) (by have : MktOff.markPrice.toNat = 112 := rfl; omega)
    have hLsNW := u64_add_nw (a := mData) (b := MktOff.lastOracleSlot) (by have : MktOff.lastOracleSlot.toNat = 120 := rfl; omega)
    have hReadLog : ∀ p, s'.readU64 p = sH.readU64 p := fun p => by unfold SvmState.readU64 SvmState.readU32; rw [hLogEq]
    refine ⟨?_, ?_⟩
    · rw [hReadLog, hsH]
      have hMpH : (sG.writeU64 (mData + MktOff.lastOracleSlot) s.slot).readU64 (mData + MktOff.markPrice) = sG.readU64 (mData + MktOff.markPrice) :=
        readU64_eq_of_memEqRange (by rw [hMpNW]; have : MktOff.markPrice.toNat = 112 := rfl; omega) fun x hx =>
          UserSecurity.mem_writeU64_outside_pure sG _ x s.slot (by rw [hLsNW]; have : MktOff.lastOracleSlot.toNat = 120 := rfl; omega)
            (fun hin => by unfold inSpan at hx; rw [hLsNW] at hin; rw [hMpNW] at hx; have : MktOff.markPrice.toNat = 112 := rfl; have : MktOff.lastOracleSlot.toNat = 120 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      rw [hMpH, hsG, UserSecurity.readU64_writeU64_same_pure sF _ _]
    · rw [hReadLog, hsH, UserSecurity.readU64_writeU64_same_pure sG _ _]
  have hAfterFunding : ∀ (sE : SvmState) (efs : UInt8) (efe adlL adlS : UInt64),
      (do if efe > 0 then
            if efs == 0 then do
              let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
              Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
            else do
              let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
              Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot s.slot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sE = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
    intro sE efs efe adlL adlS hF
    by_cases he : efe > 0
    · simp only [he, ↓reduceIte] at hF
      by_cases hs : (efs == 0) = true
      · simp only [hs, ↓reduceIte] at hF
        by_cases hrL : (rL == 0) = true
        · simp only [hrL, ↓reduceIte] at hF
          obtain ⟨_, s1, _, k1⟩ := bind_ok_elim hF; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          exact hFinalStore s4 efs efe k4
        · simp only [hrL, Bool.false_eq_true, ↓reduceIte] at hF
          obtain ⟨_, s1, _, k1⟩ := bind_ok_elim hF; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          exact hFinalStore s4 efs efe k4
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hF
        by_cases hrS : (rS == 0) = true
        · simp only [hrS, ↓reduceIte] at hF
          obtain ⟨_, s1, _, k1⟩ := bind_ok_elim hF; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          exact hFinalStore s4 efs efe k4
        · simp only [hrS, Bool.false_eq_true, ↓reduceIte] at hF
          obtain ⟨_, s1, _, k1⟩ := bind_ok_elim hF; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          exact hFinalStore s4 efs efe k4
    · simp only [he, ↓reduceIte] at hF; exact hFinalStore sE efs efe hF
  have hAfterEmpty : ∀ (sA : SvmState) (efs : UInt8) (efe : UInt64),
      (let maxOiCur := if oiL > oiS then oiL else oiS
       do if maxOiCur > 0 then do let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
          let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
          if newPrice > oldPrice then do
            Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
            let dkS ← if rS == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rS
            Program.subU64At mData MktOff.kShort dkS
          else if oldPrice > newPrice then do
            let dkL ← if rL == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rL
            Program.subU64At mData MktOff.kLong dkL
            Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
          if efe > 0 then
            if efs == 0 then do
              let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
              Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
            else do
              let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
              Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
          storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot s.slot
          log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sA = .ok () s' →
      s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
    intro sA efs efe hT
    have hAfterMaxOi : ∀ (sB : SvmState),
        (do let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
            if newPrice > oldPrice then do
              Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
              let dkS ← if rS == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rS
              Program.subU64At mData MktOff.kShort dkS
            else if oldPrice > newPrice then do
              let dkL ← if rL == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rL
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
            if efe > 0 then
              if efs == 0 then do
                let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
              else do
                let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot s.slot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sB = .ok () s' →
            s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sB hB
      obtain ⟨adlL, sC, _, kC⟩ := bind_ok_elim hB; obtain ⟨adlS, sD, _, kD⟩ := bind_ok_elim kC
      by_cases hUp : newPrice > oldPrice
      · simp only [hUp, ↓reduceIte] at kD
        obtain ⟨_, s1, _, k1⟩ := bind_ok_elim kD; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
        by_cases hrS : (rS == 0) = true
        · simp only [hrS, ↓reduceIte] at k2
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          have hAF := hAfterFunding s4 efs efe adlL adlS; simp only [hrS, ↓reduceIte] at hAF; exact hAF k4
        · simp only [hrS, Bool.false_eq_true, ↓reduceIte] at k2
          obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
          have hAF := hAfterFunding s4 efs efe adlL adlS; simp only [hrS, Bool.false_eq_true, ↓reduceIte] at hAF; exact hAF k4
      · simp only [hUp, ↓reduceIte] at kD
        by_cases hDn : oldPrice > newPrice
        · simp only [hDn, ↓reduceIte] at kD
          by_cases hrL : (rL == 0) = true
          · simp only [hrL, ↓reduceIte] at kD
            obtain ⟨_, s1, _, k1⟩ := bind_ok_elim kD; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
            obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
            have hAF := hAfterFunding s4 efs efe adlL adlS; simp only [hrL, ↓reduceIte] at hAF; exact hAF k4
          · simp only [hrL, Bool.false_eq_true, ↓reduceIte] at kD
            obtain ⟨_, s1, _, k1⟩ := bind_ok_elim kD; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
            obtain ⟨_, s3, _, k3⟩ := bind_ok_elim k2; obtain ⟨_, s4, _, k4⟩ := bind_ok_elim k3
            have hAF := hAfterFunding s4 efs efe adlL adlS; simp only [hrL, Bool.false_eq_true, ↓reduceIte] at hAF; exact hAF k4
        · simp only [hDn, ↓reduceIte] at kD; exact hAfterFunding sD efs efe adlL adlS kD
    by_cases hMo : (if oiL > oiS then oiL else oiS) > 0
    · simp only [hMo, ↓reduceIte] at hT
      obtain ⟨_, s1, _, k1⟩ := bind_ok_elim hT; obtain ⟨_, s2, _, k2⟩ := bind_ok_elim k1
      exact hAfterMaxOi s2 k2
    · simp only [hMo, ↓reduceIte] at hT; exact hAfterMaxOi sA hT
  by_cases hEmp : (oiL == 0 && oiS == 0 && rL == 0 && rS == 0) = true
  · simp only [hEmp, ↓reduceIte] at k
    obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h20; subst s20
    obtain ⟨_, s21, _, k⟩ := bind_ok_elim k; obtain ⟨_, s22, _, k⟩ := bind_ok_elim k
    obtain ⟨tpPnl, s23, _, k⟩ := bind_ok_elim k
    have ⟨hMp', hLs'⟩ : s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      by_cases hTp : (tpPnl == 0) = true
      · simp only [hTp, ↓reduceIte] at k
        obtain ⟨_, s24, _, k⟩ := bind_ok_elim k; obtain ⟨_, s25, _, k⟩ := bind_ok_elim k
        exact hAfterEmpty s25 0 0 k
      · simp only [hTp, Bool.false_eq_true, ↓reduceIte] at k
        obtain ⟨_, s24, _, k⟩ := bind_ok_elim k; exact hAfterEmpty s24 0 0 k
    rcases Bool.and_eq_true _ _ |>.mp hEmp with ⟨hE123, hE4⟩
    rcases Bool.and_eq_true _ _ |>.mp hE123 with ⟨hE12, hE3⟩
    rcases Bool.and_eq_true _ _ |>.mp hE12 with ⟨hE1, hE2⟩
    have h0L : (s.readU64 (mData + MktOff.oiLong)).toNat = 0 := by rw [← hOiLS, beq_iff_eq.mp hE1]; rfl
    have h0S : (s.readU64 (mData + MktOff.oiShort)).toNat = 0 := by rw [← hOiSS, beq_iff_eq.mp hE2]; rfl
    have h0RL : (s.readU64 (mData + MktOff.rawBasisLong)).toNat = 0 := by rw [← hRLS, beq_iff_eq.mp hE3]; rfl
    have h0RS : (s.readU64 (mData + MktOff.rawBasisShort)).toNat = 0 := by rw [← hRSS, beq_iff_eq.mp hE4]; rfl
    exact ⟨hSlotLt, by rw [hMp']; exact hNpPos, by rw [hMp']; exact hNpMax, hLs', fun hNonEmp => by dsimp only [mData] at h0L h0S h0RL h0RS; rcases hNonEmp with h | h | h | h <;> omega⟩
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at k
    obtain ⟨rawMaxMove, s20, h20, k⟩ := bind_ok_elim k; have ⟨hMmEq, _⟩ := UserSecurity.loadU64_ok_pure h20; subst s20
    have hMmS : rawMaxMove = s.readU64 (mData + MktOff.maxMoveBps) := hMmEq.trans (hReadS8 _ (by decide))
    let effMaxMove := if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove
    obtain ⟨maxAllowed, s21, h21, k⟩ := bind_ok_elim k
    have ⟨_, hMaEq, _, _⟩ := Math.mulDiv64_ok_spec oldPrice effMaxMove BPS_DEN maxAllowed s8 s21 (by omega) h21
    obtain ⟨fundingCfg, s22, h22, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h22; subst s22
    have hAfterRamp : ∀ (sR : SvmState) (efs : UInt8) (efe : UInt64),
        (do if maxAllowed > 0 && (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) >= maxAllowed >>> 1 then
              storeU64 mData MktOff.lastRampSlot s.slot
            let maxOiCur := if oiL > oiS then oiL else oiS
            if maxOiCur > 0 then do let curNot ← Math.mulDiv64Ceil maxOiCur newPrice POS_SCALE; SolanaM.require (curNot <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded
            let adlL ← loadU64 mData MktOff.adlLong; let adlS ← loadU64 mData MktOff.adlShort
            if newPrice > oldPrice then do
              Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
              let dkS ← if rS == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rS
              Program.subU64At mData MktOff.kShort dkS
            else if oldPrice > newPrice then do
              let dkL ← if rL == 0 then pure (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) else Math.mulDiv64Ceil oiL (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) rL
              Program.subU64At mData MktOff.kLong dkL
              Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) ADL_ONE)
            if efe > 0 then
              if efs == 0 then do
                let dkL ← if rL == 0 then pure efe else Math.mulDiv64Ceil oiL efe rL
                Program.subU64At mData MktOff.kLong dkL; Program.addU64At mData MktOff.kShort (← Math.mulDiv64 adlS efe ADL_ONE)
              else do
                let dkS ← if rS == 0 then pure efe else Math.mulDiv64Ceil oiS efe rS
                Program.subU64At mData MktOff.kShort dkS; Program.addU64At mData MktOff.kLong (← Math.mulDiv64 adlL efe ADL_ONE)
            storeU64 mData MktOff.markPrice newPrice; storeU64 mData MktOff.lastOracleSlot s.slot
            log64 EvtTag.oracle (← loadU64 mData MktOff.marketId) newPrice efs.toUInt64 efe) sR = .ok () s' →
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      intro sR efs efe hR
      by_cases hrm : (decide (maxAllowed > 0) && decide ((if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice) >= maxAllowed >>> 1)) = true
      · simp only [hrm, ↓reduceIte] at hR; obtain ⟨_, sA, _, kA⟩ := bind_ok_elim hR; exact hAfterEmpty sA efs efe kA
      · simp only [hrm, Bool.false_eq_true, ↓reduceIte] at hR; exact hAfterEmpty sR efs efe hR
    have hDiffLe : (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice).toNat ≤ maxAllowed.toNat ∧
        s'.readU64 (mData + MktOff.markPrice) = newPrice ∧ s'.readU64 (mData + MktOff.lastOracleSlot) = s.slot := by
      by_cases hFc : (fundingCfg != 0) = true
      · simp only [hFc, ↓reduceIte] at k
        obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h23; subst s23
        obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k; have ⟨hClB, _⟩ := UserSecurity.require_ok_elim h24; subst s24
        obtain ⟨_, s25, _, k⟩ := bind_ok_elim k; obtain ⟨_, s26, _, k⟩ := bind_ok_elim k
        obtain ⟨⟨fs, fe, _⟩, s27, _, k⟩ := bind_ok_elim k; obtain ⟨_, s28, _, k⟩ := bind_ok_elim k
        have ⟨hMp', hLs'⟩ := hAfterRamp s28 fs fe k
        exact ⟨UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB), hMp', hLs'⟩
      · simp only [hFc, Bool.false_eq_true, ↓reduceIte] at k
        obtain ⟨totMove, s23, h23, k⟩ := bind_ok_elim k
        have ⟨_, hTotN, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h23; subst s23
        obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k; have ⟨hClB, _⟩ := UserSecurity.require_ok_elim h24; subst s24
        have ⟨hMp', hLs'⟩ := hAfterRamp s21 fundSign fundE6 k
        have hTotLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hClB); exact ⟨by omega, hMp', hLs'⟩
    have ⟨hDiffLeMa, hMp', hLs'⟩ := hDiffLe
    have hDiffEq : (if newPrice >= oldPrice then newPrice - oldPrice else oldPrice - newPrice).toNat = natAbsDiff newPrice.toNat oldPrice.toNat := by
      unfold natAbsDiff
      by_cases hge : newPrice ≥ oldPrice
      · have hgeN : oldPrice.toNat ≤ newPrice.toNat := UInt64.le_iff_toNat_le.mp hge
        simp only [hge, ↓reduceIte]
        by_cases hle : newPrice.toNat ≤ oldPrice.toNat <;> simp only [hle, ↓reduceIte] <;> rw [u64_sub_nw hgeN] <;> omega
      · have hltN : newPrice.toNat < oldPrice.toNat := by have : ¬ oldPrice.toNat ≤ newPrice.toNat := fun hc => hge (UInt64.le_iff_toNat_le.mpr hc); omega
        simp only [hge, ↓reduceIte, Nat.le_of_lt hltN]; exact u64_sub_nw (Nat.le_of_lt hltN)
    have hShr1 : ∀ v : UInt64, (v >>> 1).toNat = v.toNat / 2 := fun v => by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    have hEffLeRaw : effMaxMove.toNat ≤ rawMaxMove.toNat := by
      show (if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove).toNat ≤ rawMaxMove.toNat
      by_cases hc : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, hShr1] <;> omega
    have hB1 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * effMaxMove.toNat) / BPS_DEN.toNat := by rw [← hDiffEq, ← hMaEq]; exact hDiffLeMa
    have hB2 : natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * rawMaxMove.toNat) / BPS_DEN.toNat :=
      Nat.le_trans hB1 (Nat.div_le_div_right (Nat.mul_le_mul_left _ hEffLeRaw))
    refine ⟨hSlotLt, by rw [hMp']; exact hNpPos, by rw [hMp']; exact hNpMax, hLs', fun _ => ?_⟩
    rw [hMp', ← hOpS, ← hMmS, ← hLsS]
    refine ⟨hB1, hB2, fun hDt1 hGt1 => ?_⟩
    have hDt1U : s.slot = lastSlot + 1 := UInt64.toNat_inj.mp (by rw [u64_add_nw (by have := s.slot.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)]; exact hDt1)
    have hCond : (s.slot == lastSlot + 1 && rawMaxMove > 1) = true := by
      rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr hDt1U, decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hGt1)⟩
    have hEffHalf : effMaxMove.toNat = rawMaxMove.toNat / 2 := by
      show (if s.slot == lastSlot + 1 && rawMaxMove > 1 then rawMaxMove >>> 1 else rawMaxMove).toNat = rawMaxMove.toNat / 2
      simp only [hCond, ↓reduceIte, hShr1]
    rwa [hEffHalf] at hB1

/-- **P3 PART 2 (`p3_compiled_oracle_clamp_and_survival_slots`)**:
    1-slot and `k`-slot survival corollaries from IM above MM under `p3_compiled_handleUpdateOracle_speed_limit`. -/
theorem p3_compiled_oracle_clamp_and_survival_slots
    (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat)
    (hClamp : natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat)
    (hBuf : mmBps + effMaxMove ≤ imBps)
    (hIm : T7T8.ceilDiv (T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀) :
    let notional₀ := T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    let diff := natAbsDiff newPrice oldPrice
    let loss := T7T8.ceilDiv (effQty * diff) POS_SCALE.toNat
    loss ≤ T7T8.ceilDiv (effQty * ((oldPrice * effMaxMove) / BPS_DEN.toNat)) POS_SCALE.toNat ∧
    loss ≤ T7T8.ceilDiv (notional₀ * effMaxMove) BPS_DEN.toNat ∧
    (notional₀ * mmBps) / BPS_DEN.toNat + loss ≤ equity₀ ∧
    (newPrice ≤ oldPrice →
      (T7T8.ceilDiv (effQty * newPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat + loss ≤ equity₀) ∧
    (∀ (P : Nat → Nat) (stepBps k kMoveBps : Nat),
      P 0 = oldPrice →
      (∀ t, natAbsDiff (P (t + 1)) (P t) ≤ (P t * stepBps) / BPS_DEN.toNat) →
      P k * BPS_DEN.toNat ^ k ≤ P 0 * (BPS_DEN.toNat + stepBps) ^ k ∧
      P 0 * (BPS_DEN.toNat - stepBps) ^ k ≤ P k * BPS_DEN.toNat ^ k ∧
      (natAbsDiff (P k) (P 0) * BPS_DEN.toNat ≤ P 0 * kMoveBps →
       mmBps + kMoveBps ≤ imBps →
       (notional₀ * mmBps) / BPS_DEN.toNat + T7T8.ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat ≤ equity₀)) := by
  have hBpsPos : 0 < BPS_DEN.toNat := by decide
  have hScalePos : 0 < POS_SCALE.toNat := by decide
  have hCeilMono : ∀ {a b d : Nat}, a ≤ b → T7T8.ceilDiv a d ≤ T7T8.ceilDiv b d := fun {a b d} hab => by
    unfold T7T8.ceilDiv; by_cases hd : d = 0
    · simp [hd]
    · by_cases ha : a = 0
      · simp [ha]
      · have hb : b ≠ 0 := by omega
        simp only [hd, ha, hb, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact Nat.div_le_div_right (by omega)
  have hCeilOfMulLe : ∀ {a d K : Nat}, 0 < d → a ≤ K * d → T7T8.ceilDiv a d ≤ K := fun {a d K} hd hle => by
    unfold T7T8.ceilDiv; by_cases ha : a = 0
    · simp [ha]
    · have hd0 : d ≠ 0 := by omega
      simp only [hd0, ha, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.div_le_iff_le_mul_add_pred hd).mpr (by rw [Nat.mul_comm d K]; omega)
  have hLossOfRatio : ∀ {dP mBps : Nat}, dP * BPS_DEN.toNat ≤ oldPrice * mBps →
      T7T8.ceilDiv (effQty * dP) POS_SCALE.toNat ≤
        T7T8.ceilDiv (T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mBps) BPS_DEN.toNat := fun {dP mBps} hRat => by
    let not₀ := T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    let K := T7T8.ceilDiv (not₀ * mBps) BPS_DEN.toNat
    refine hCeilOfMulLe hScalePos (Nat.le_of_mul_le_mul_right ?_ hBpsPos)
    calc effQty * dP * BPS_DEN.toNat = effQty * (dP * BPS_DEN.toNat) := Nat.mul_assoc _ _ _
      _ ≤ effQty * (oldPrice * mBps) := Nat.mul_le_mul_left _ hRat
      _ = (effQty * oldPrice) * mBps := (Nat.mul_assoc _ _ _).symm
      _ ≤ (not₀ * POS_SCALE.toNat) * mBps := Nat.mul_le_mul_right _ (T7T8.mul_le_ceilDiv_mul hScalePos)
      _ = (not₀ * mBps) * POS_SCALE.toNat := Nat.mul_right_comm _ _ _
      _ ≤ (K * BPS_DEN.toNat) * POS_SCALE.toNat := Nat.mul_le_mul_right _ (T7T8.mul_le_ceilDiv_mul hBpsPos)
      _ = K * POS_SCALE.toNat * BPS_DEN.toNat := Nat.mul_right_comm _ _ _
  have hFloorPlusCeil : ∀ {a b d : Nat}, 0 < d → a / d + T7T8.ceilDiv b d ≤ T7T8.ceilDiv (a + b) d := fun {a b d} hd => by
    unfold T7T8.ceilDiv; have hd0 : d ≠ 0 := by omega
    by_cases hb : b = 0
    · simp only [hb, Nat.add_zero]
      by_cases ha : a = 0
      · simp [ha]
      · simp only [hd0, ha, Bool.false_or, Bool.or_true, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.div_le_div_right (by omega)
    · have hab : a + b ≠ 0 := by omega
      simp only [hd0, hb, hab, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hma := Nat.div_add_mod a d; have hmb := Nat.div_add_mod (b + d - 1) d
      have hdm : d * (a / d + (b + d - 1) / d) ≤ a + b + d - 1 := by rw [Nat.mul_add]; omega
      exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact hdm)
  have hRat1 : natAbsDiff newPrice oldPrice * BPS_DEN.toNat ≤ oldPrice * effMaxMove :=
    Nat.le_trans (Nat.mul_le_mul_right _ hClamp) (Nat.div_mul_le_self _ _)
  have hL1 := hCeilMono (d := POS_SCALE.toNat) (Nat.mul_le_mul_left effQty hClamp)
  have hL2 := hLossOfRatio hRat1
  have hSurv1 : (T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
      T7T8.ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀ := by
    let not₀ := T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat
    calc (not₀ * mmBps) / BPS_DEN.toNat + T7T8.ceilDiv (effQty * natAbsDiff newPrice oldPrice) POS_SCALE.toNat
        ≤ (not₀ * mmBps) / BPS_DEN.toNat + T7T8.ceilDiv (not₀ * effMaxMove) BPS_DEN.toNat := Nat.add_le_add_left hL2 _
      _ ≤ T7T8.ceilDiv (not₀ * mmBps + not₀ * effMaxMove) BPS_DEN.toNat := hFloorPlusCeil hBpsPos
      _ = T7T8.ceilDiv (not₀ * (mmBps + effMaxMove)) BPS_DEN.toNat := by rw [Nat.mul_add]
      _ ≤ T7T8.ceilDiv (not₀ * imBps) BPS_DEN.toNat := hCeilMono (Nat.mul_le_mul_left _ hBuf)
      _ ≤ equity₀ := hIm
  refine ⟨hL1, hL2, hSurv1, fun hDrop =>
    Nat.le_trans (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (hCeilMono (Nat.mul_le_mul_left _ hDrop)))) _) hSurv1,
    fun P stepBps k kMoveBps hP0 hSteps => ?_⟩
  have hUp : ∀ t, P (t + 1) * BPS_DEN.toNat ≤ P t * (BPS_DEN.toNat + stepBps) := fun t => by
    have ht := hSteps t; unfold natAbsDiff at ht
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    by_cases hle : P (t + 1) ≤ P t
    · rw [Nat.mul_add]; exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_add_right _ _)
    · simp only [hle, ↓reduceIte] at hMul; rw [Nat.sub_mul] at hMul; rw [Nat.mul_add]; omega
  have hDn : ∀ t, P t * (BPS_DEN.toNat - stepBps) ≤ P (t + 1) * BPS_DEN.toNat := fun t => by
    have ht := hSteps t; unfold natAbsDiff at ht
    have hMul := Nat.le_trans (Nat.mul_le_mul_right _ ht) (Nat.div_mul_le_self (P t * stepBps) BPS_DEN.toNat)
    by_cases hle : P (t + 1) ≤ P t
    · simp only [hle, ↓reduceIte] at hMul; rw [Nat.sub_mul] at hMul; rw [Nat.mul_sub]; omega
    · exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ (by omega))
  refine ⟨T7T8.oracle_clamp_step_compound P stepBps hUp k,
          T7T8.oracle_clamp_down_compound P stepBps hDn k, fun hKMove hKBuf => ?_⟩
  rw [hP0] at hKMove
  have hLK := hLossOfRatio hKMove
  let not₀ := T7T8.ceilDiv (effQty * oldPrice) POS_SCALE.toNat
  calc (not₀ * mmBps) / BPS_DEN.toNat + T7T8.ceilDiv (effQty * natAbsDiff (P k) (P 0)) POS_SCALE.toNat
      ≤ (not₀ * mmBps) / BPS_DEN.toNat + T7T8.ceilDiv (not₀ * kMoveBps) BPS_DEN.toNat := Nat.add_le_add_left (by rwa [hP0]) _
    _ ≤ T7T8.ceilDiv (not₀ * mmBps + not₀ * kMoveBps) BPS_DEN.toNat := hFloorPlusCeil hBpsPos
    _ = T7T8.ceilDiv (not₀ * (mmBps + kMoveBps)) BPS_DEN.toNat := by rw [Nat.mul_add]
    _ ≤ T7T8.ceilDiv (not₀ * imBps) BPS_DEN.toNat := hCeilMono (Nat.mul_le_mul_left _ hKBuf)
    _ ≤ equity₀ := hIm

/-! ===========================================================================
    SECTION 4: P5 — IMMUTABLE FEE RATE (`computeMarginReq` + `creditTradeFee` + `PercolatorBoundedTrace`)
    =========================================================================== -/

/-- **P5 PART 1 (`p5_compiled_tradeFee_compute_and_credit`)**:
    Directly on compiled `Program.computeMarginReq` (used in `tradeCore` lines 1478 & 1641 with
    `mData + MktOff.tradeFeeBps`) and compiled `Program.creditTradeFee`:
    computes exact trade fee from `mData + MktOff.tradeFeeBps`, splits `rewFee = ⌊totalFee * rewardBps / BPS_DEN⌋`
    from `mData + MktOff.rewardBps`, and conserves 100% (`rewFee + remFee = totalFee`). -/
theorem p5_compiled_tradeFee_compute_and_credit
    {dData mData qty markP totalFee fee : UInt64} {s sFee s' : SvmState}
    (hSpLo : 32 ≤ s.stackSp.toNat)
    (hFeeOk : Program.computeMarginReq qty markP (s.readU64 (mData + MktOff.tradeFeeBps)) s = .ok fee sFee)
    (hCredOk : Program.creditTradeFee dData mData totalFee s = .ok () s') :
    let tradeFeeBps := s.readU64 (mData + MktOff.tradeFeeBps)
    let rewBps := (s.writeU64 (dData + DexOff.totalCapital)
      (s.readU64 (dData + DexOff.totalCapital) - totalFee)).readU64 (mData + MktOff.rewardBps)
    let rewFee := T10.floorMulDiv totalFee.toNat rewBps.toNat BPS_DEN.toNat
    let remFee := totalFee.toNat - rewFee
    fee.toNat = (if qty == 0 then 0 else T7T8.ceilDiv (T7T8.ceilDiv (qty.toNat * markP.toNat) POS_SCALE.toNat * tradeFeeBps.toNat) BPS_DEN.toNat) ∧
    rewFee * BPS_DEN.toNat ≤ totalFee.toNat * rewBps.toNat ∧
    (rewBps.toNat ≤ BPS_DEN.toNat → rewFee + remFee = totalFee.toNat) := by
  have ⟨hFloor, hSum⟩ := T10.compiled_creditTradeFee_reward_rounds_down_and_conserves dData mData totalFee s s' hCredOk
  refine ⟨?_, hFloor, hSum⟩
  unfold Program.computeMarginReq at hFeeOk
  by_cases hq0 : (qty == 0) = true
  · simp only [hq0, ↓reduceIte] at hFeeOk ⊢; cases hFeeOk; rfl
  · simp only [hq0, Bool.false_eq_true, ↓reduceIte] at hFeeOk ⊢
    obtain ⟨notional, s1, h1, k1⟩ := bind_ok_elim hFeeOk
    have hM1 := Math.mulDiv64Ceil_ok_spec qty markP POS_SCALE notional s s1 (by omega) h1
    have hSp1 : 8 ≤ s1.stackSp.toNat := by
      rcases hM1.2.2.1 with hEq | hSub
      · rw [hEq]; omega
      · rw [hSub, u64_sub_nw (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; have : (8 : UInt64).toNat = 8 := rfl; omega
    have hM2 := Math.mulDiv64Ceil_ok_spec notional (s.readU64 (mData + MktOff.tradeFeeBps)) BPS_DEN fee s1 sFee hSp1 k1
    have hCeil : ∀ x d : Nat, 0 < d → (x + d - 1) / d = T7T8.ceilDiv x d := fun x d hd => by
      unfold T7T8.ceilDiv; have hd0 : d ≠ 0 := by omega
      by_cases hx : x = 0
      · subst hx; simp only [hd0, decide_false, decide_true, Bool.or_true, ↓reduceIte, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      · simp [hd0, hx]
    rw [hM2.2.1, hM1.2.1, hCeil _ _ (by decide), hCeil _ _ (by decide)]

/-- **P5 PART 2 (`p5_compiled_creditTradeFee_uses_immutable_rate`)**:
    Over ANY **`PercolatorBoundedTrace`** (ZERO `hPosShares`, ZERO `ChainWatchInv`!) starting from
    an initialized market `c₀.accts mKey = some a₀`:
    every live state `cₙ` has permanently immutable birth `tradeFeeBps` (184..191), `rewardBps` (352..359),
    `fundingCfg` (400..407), `liqFeeBps` (176..183), `imBps` (160..167), `mmBps` (168..175), `maxMoveBps` (192..199)! -/
theorem p5_compiled_creditTradeFee_uses_immutable_rate
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop} (mKey : Pubkey)
    {c₀ cₙ : Chain} {a₀ aₙ : ChainAcct}
    (hTr : PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ)
    (hStart : c₀.accts mKey = some a₀) (hStartInit : ChainIsInitMarket df.percProgId a₀)
    (hEnd : cₙ.accts mKey = some aₙ) (hEndLive : byteArrayReadU32 aₙ.data 0 = MAGIC_MARKET) :
    ChainIsInitMarket df.percProgId aₙ ∧
    chainMktTradeFeeBps cₙ mKey = chainMktTradeFeeBps c₀ mKey ∧
    chainMktRewardBps cₙ mKey = chainMktRewardBps c₀ mKey ∧
    chainMktFundingCfg cₙ mKey = chainMktFundingCfg c₀ mKey ∧
    byteArrayReadU64 aₙ.data MktOff.liqFeeBps.toNat = byteArrayReadU64 a₀.data MktOff.liqFeeBps.toNat ∧
    byteArrayReadU64 aₙ.data MktOff.imBps.toNat = byteArrayReadU64 a₀.data MktOff.imBps.toNat ∧
    byteArrayReadU64 aₙ.data MktOff.mmBps.toNat = byteArrayReadU64 a₀.data MktOff.mmBps.toNat ∧
    byteArrayReadU64 aₙ.data MktOff.maxMoveBps.toNat = byteArrayReadU64 a₀.data MktOff.maxMoveBps.toNat := by
  have hLife : ∃ a, cₙ.accts mKey = some a ∧
      ((ChainIsInitMarket df.percProgId a ∧ ∀ i, MktBirthParamOff i → byteArrayRead a.data i = byteArrayRead a₀.data i) ∨
       ChainIsClosedMarket df.percProgId a) := by
    clear hEnd hEndLive
    induction hTr with
    | refl => exact ⟨a₀, hStart, Or.inl ⟨hStartInit, fun _ _ => rfl⟩⟩
    | @step c1 c2 _ hStep ih =>
      obtain ⟨a1, hGet1, hSt1⟩ := ih
      have hDispStep : ∀ (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray),
          AgaveTxBounds c1 metas signers ix →
          ∃ a2, (executeChainTxn c1 df.percProgId Program.dispatch metas signers ix).accts mKey = some a2 ∧
            ((ChainIsInitMarket df.percProgId a2 ∧ ∀ i, MktBirthParamOff i → byteArrayRead a2.data i = byteArrayRead a₀.data i) ∨
             ChainIsClosedMarket df.percProgId a2) := fun metas signers ix hB => by
        unfold executeChainTxn; dsimp only
        cases hD : Program.dispatch ACC_MEM_LO (serializeTx c1 metas signers ix df.percProgId) with
        | err _ _ => exact ⟨a1, hGet1, hSt1⟩
        | ok v sPost =>
          cases v; rcases hSt1 with ⟨hI1, hEq1⟩ | hCl1
          · obtain ⟨a2, hA2, ⟨hI2, hEq2⟩ | ⟨_, hC2⟩⟩ :=
              percolator_dispatch_preserves_mktBirthParams_or_closed hB df.percProgNeSpl hGet1 hI1 hD
            · exact ⟨a2, hA2, Or.inl ⟨hI2, fun i hi => (hEq2 i hi).trans (hEq1 i hi)⟩⟩
            · exact ⟨a2, hA2, Or.inr hC2⟩
          · obtain ⟨a2, hA2, hC2, _⟩ := percolator_dispatch_closedMarket_absorbing hB df.percProgNeSpl hGet1 hCl1 hD
            exact ⟨a2, hA2, Or.inr hC2⟩
      cases hStep with
      | tick _ hAccts => exact ⟨a1, by rw [hAccts]; exact hGet1, hSt1⟩
      | externalTx hProg _ _ _ =>
        rcases hSt1 with ⟨hI1, hEq1⟩ | hCl1
        · obtain ⟨lam', _, hGet2⟩ := hProg mKey a1 hGet1 hI1.1
          exact ⟨{ a1 with lamports := lam' }, hGet2, Or.inl ⟨hI1, hEq1⟩⟩
        · obtain ⟨lam', _, hGet2⟩ := hProg mKey a1 hGet1 hCl1.1
          exact ⟨{ a1 with lamports := lam' }, hGet2, Or.inr hCl1⟩
      | targetTx metas signers ix _ hB => exact hDispStep metas signers ix hB
      | inboundCpi metas signers ix _ hB => exact hDispStep metas signers ix hB
      | matcherTx metas signers ix hCpi hPol hOp23 _ hB =>
        unfold executeChainTxnWithCpi; dsimp only
        cases hD : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c1 metas signers ix df.percProgId hCpi) with
        | err _ _ => exact ⟨a1, hGet1, hSt1⟩
        | ok v sPost =>
          cases v; rcases hSt1 with ⟨hI1, hEq1⟩ | hCl1
          · obtain ⟨a2, hA2, ⟨hI2, hEq2⟩ | ⟨_, hC2⟩⟩ :=
              percolator_op23_matcher_preserves_mktBirthParams hB hPol hOp23 hGet1 hI1 hD
            · exact ⟨a2, hA2, Or.inl ⟨hI2, fun i hi => (hEq2 i hi).trans (hEq1 i hi)⟩⟩
            · exact ⟨a2, hA2, Or.inr hC2⟩
          · obtain ⟨a2, hA2, hC2, _⟩ :=
              percolator_op23_matcher_closedMarket_absorbing hB hPol hOp23 hGet1 hCl1 hD
            exact ⟨a2, hA2, Or.inr hC2⟩
  obtain ⟨a', hGet', ⟨hInitN, hEqN⟩ | hClosedN⟩ := hLife
  · rw [hEnd] at hGet'; cases hGet'
    have hU64Birth : ∀ off : UInt64, (∀ k, k < 8 → MktBirthParamOff (off.toNat + k)) →
        byteArrayReadU64 aₙ.data off.toNat = byteArrayReadU64 a₀.data off.toNat := fun off hB =>
      byteArrayReadU64_eq_of_range fun k hk => hEqN _ (hB k hk)
    have hTfb := hU64Birth MktOff.tradeFeeBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.tradeFeeBps.toNat = 184 := rfl; omega)))))
    have hRew := hU64Birth MktOff.rewardBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.rewardBps.toNat = 352 := rfl; omega))))))
    have hFcg := hU64Birth MktOff.fundingCfg (fun k hk => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by have : MktOff.fundingCfg.toNat = 400 := rfl; omega))))))
    have hLiq := hU64Birth MktOff.liqFeeBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.liqFeeBps.toNat = 176 := rfl; omega)))))
    have hIm  := hU64Birth MktOff.imBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.imBps.toNat = 160 := rfl; omega)))))
    have hMm  := hU64Birth MktOff.mmBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.mmBps.toNat = 168 := rfl; omega)))))
    have hMv  := hU64Birth MktOff.maxMoveBps (fun k hk => Or.inr (Or.inr (Or.inr (Or.inl (by have : MktOff.maxMoveBps.toNat = 192 := rfl; omega)))))
    refine ⟨hInitN, ?_, ?_, ?_, hLiq, hIm, hMm, hMv⟩
    · unfold chainMktTradeFeeBps Chain.acctOrEmpty; rw [hEnd, hStart]; exact hTfb
    · unfold chainMktRewardBps Chain.acctOrEmpty; rw [hEnd, hStart]; exact hRew
    · unfold chainMktFundingCfg Chain.acctOrEmpty; rw [hEnd, hStart]; exact hFcg
  · rw [hEnd] at hGet'; cases hGet'; have hC := hClosedN.2.2; rw [hEndLive] at hC; exact absurd hC (by decide)

/-! ===========================================================================
    SECTION 5: SHARED CHAIN-COMMIT & COMPILED PER-OP P1/P4 FRAME HELPERS
    =========================================================================== -/

/-- Portfolio account `a` is an initialized, live `MAGIC_PORTFOLIO` owned by `progId`. -/
def ChainPflActive (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO

/-- Portfolio account `a` has been permanently closed (`MAGIC_CLOSED`). -/
def ChainPflClosed (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = PflOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED

private theorem commitTx_acct_bytes_of_slot_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (k : Pubkey) (oldAcct : ChainAcct) (P : Nat → Prop)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts k = some oldAcct)
    (hSlot : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = k →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ i, i < oldAcct.data.size → P i →
        sPost.mem (AccountView.dataPtr p + UInt64.ofNat i) =
          (serializeTx c metas signers ix progId).mem (AccountView.dataPtr p + UInt64.ofNat i))) :
    ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧
      (∀ i, i < oldAcct.data.size → P i → byteArrayRead a'.data i = byteArrayRead oldAcct.data i) := by
  by_cases hWrt : metaIsWritable metas k = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hOwn, hLen, hByt⟩ := hSlot j hj hkj hnd
    obtain ⟨a', hA', hAOwn, hASz, _, hReadB, _, _, _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost k oldAcct hB hOld j hj hkj hnd hWrt hOwn hLen
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOrK : c.acctOrEmpty (metas[j]'hj).key = oldAcct := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    refine ⟨a', hA', hAOwn, hASz, fun i hi hPi => ?_⟩
    rw [hReadB i hi, hByt i hi hPi]
    have hPre := hI.2.2.2.2.2.2.2.2.2 i (by rw [hOrK]; exact hi)
    rwa [hOrK] at hPre
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨oldAcct, by rw [hRO, hOld], rfl, rfl, fun _ _ _ => rfl⟩

private theorem commitTx_pfl_leg_of_slot_agree
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (pKey : Pubkey) (pA : ChainAcct) (slotB : Nat)
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts pKey = some pA)
    (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hSlot : ∀ (j : Nat) (hj : j < metas.length),
      (metas[j]'hj).key = pKey →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) 4 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
      (∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB)) PflOff.legStride.toNat x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x)) :
    ∃ a', (commitTx c metas signers sPost).accts pKey = some a' ∧
      ChainPflActive progId a' ∧ ChainLegBitIdentical c (commitTx c metas signers sPost) pKey slotB := by
  let P : Nat → Prop := fun i => i < 4 ∨ (legByteOff slotB ≤ i ∧ i < legByteOff slotB + PflOff.legStride.toNat)
  have hRes := commitTx_acct_bytes_of_slot_agree c metas signers ix progId sPost pKey pA P hB hOld fun j hj hkj hnd => by
    have ⟨hO, hL, hM, hLeg⟩ := hSlot j hj hkj hnd
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOrK : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    have hPHi : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + pA.data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by rw [← hOrK]; exact hI.2.1
    have hDNat := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [hDNat, ← hAct.2.1]; omega
    have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
    have hLpNat := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
    rw [hSlU] at hLpNat
    refine ⟨hO, hL, fun i hi hPi => ?_⟩
    have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hDNat]; omega)
    rcases hPi with h4 | ⟨hL1, hL2⟩
    · exact hM _ ⟨by omega, by omega⟩
    · exact hLeg _ ⟨by rw [hLpNat]; omega, by rw [hLpNat]; omega⟩
  obtain ⟨a', hA', hAOwn, hASz, hByt⟩ := hRes
  have hMag : byteArrayReadU32 a'.data 0 = MAGIC_PORTFOLIO := by
    rw [← hAct.2.2]
    exact byteArrayReadU32_eq_of_range fun k hk => by
      simpa using hByt k (by rw [hAct.2.1]; have : PflOff.size.toNat = 976 := rfl; omega) (Or.inl hk)
  refine ⟨a', hA', ⟨hAOwn.trans hAct.1, hASz.trans hAct.2.1, hMag⟩, fun off hoff => ?_⟩
  unfold Chain.acctOrEmpty; rw [hA', hOld]
  have hFit : legByteOff slotB + off < pA.data.size := by
    rw [hAct.2.1]; unfold legByteOff; rw [show PflOff.legStride.toNat = 104 from rfl] at hoff ⊢
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  exact hByt (legByteOff slotB + off) hFit (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff _⟩)

private theorem slot_to_valid_layout1
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {jd jm jp : Nat}
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp : jp < metas.length)
    (hdm : jd ≠ jm) (hdp : jd ≠ jp) (hmp : jm ≠ jp)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
    (hSzD : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hSzM : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hSzP : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) :
    UserSecurity.ValidLayout1
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) := by
  have hVD := ChainDispatch.serializeTx_slot_valid_and_disj_progId c metas signers ix progId hB hjd hndD
  have hVM := ChainDispatch.serializeTx_slot_valid_and_disj_progId c metas signers ix progId hB hjm hndM
  have hVP := ChainDispatch.serializeTx_slot_valid_and_disj_progId c metas signers ix progId hB hjp hndP
  have hDM := ChainDispatch.serializeTx_nonDup_pair_disjoint c metas signers ix progId hB hjd hjm hdm hndD hndM
  have hDP := ChainDispatch.serializeTx_nonDup_pair_disjoint c metas signers ix progId hB hjd hjp hdp hndD hndP
  have hMP := ChainDispatch.serializeTx_nonDup_pair_disjoint c metas signers ix progId hB hjm hjp hmp hndM hndP
  have hFD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).dataLen = DexOff.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hjd hndD).2.2.2.2.2.2, hSzD]; rfl
  have hFM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).dataLen = MktOff.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hjm hndM).2.2.2.2.2.2, hSzM]; rfl
  have hFP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).dataLen = PflOff.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hjp hndP).2.2.2.2.2.2, hSzP]; rfl
  have hBD : UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) DexOff.size := hFD ▸ hVD.2.2.2
  have hBM : UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) MktOff.size := hFM ▸ hVM.2.2.2
  have hBP : UserSecurity.ValidAccBuf (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp) PflOff.size := hFP ▸ hVP.2.2.2
  have hDD := UserSecurity.validAccBuf_dataPtr hBD
  have hMM := UserSecurity.validAccBuf_dataPtr hBM
  have hPP := UserSecurity.validAccBuf_dataPtr hBP
  exact {
    dLo := hDD.2.1, dHi := hDD.2.2, mLo := hMM.2.1, mHi := hMM.2.2, pLo := hPP.2.1, pHi := hPP.2.2
    dm := by have := hDM.2.2; rw [hFD, hFM] at this; exact this
    dp := by have := hDP.2.2; rw [hFD, hFP] at this; exact this
    mp := by have := hMP.2.2; rw [hFM, hFP] at this; exact this }

private theorem slot_to_valid_layout2
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {jd jm jp1 jp2 : Nat}
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hdm : jd ≠ jm) (hdp1 : jd ≠ jp1) (hdp2 : jd ≠ jp2) (hmp1 : jm ≠ jp1) (hmp2 : jm ≠ jp2) (hp12 : jp1 ≠ jp2)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hSzD : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hSzM : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hSzP1 : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hSzP2 : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat) :
    UserSecurity.ValidLayout2
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) := by
  have h1 := slot_to_valid_layout1 (progId := progId) hB hjd hjm hjp1 hdm hdp1 hmp1 hndD hndM hndP1 hSzD hSzM hSzP1
  have h2 := slot_to_valid_layout1 (progId := progId) hB hjd hjm hjp2 hdm hdp2 hmp2 hndD hndM hndP2 hSzD hSzM hSzP2
  have h12 := ChainDispatch.serializeTx_nonDup_pair_disjoint c metas signers ix progId hB hjp1 hjp2 hp12 hndP1 hndP2
  have hFP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).dataLen = PflOff.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hjp1 hndP1).2.2.2.2.2.2, hSzP1]; rfl
  have hFP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).dataLen = PflOff.size := by
    rw [(txAccSpecs_nonDup_fields c metas signers hjp2 hndP2).2.2.2.2.2.2, hSzP2]; rfl
  exact { l1 := h1, l2 := h2, p12 := by have := h12.2.2; rw [hFP1, hFP2] at this; exact this }

theorem slot_size_of_readU64
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {sz : UInt64} (hR : (serializeTx c metas signers ix progId).readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + ABI.accDataLenOffset) = sz) :
    (c.acctOrEmpty (metas[j]'hj).key).data.size = sz.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  rw [hI.2.2.2.2.2.2.1] at hR
  have hSm := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
  have hEq := congrArg UInt64.toNat hR
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hEq
  exact hEq

theorem slot_disj_span_of_ne
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    let pi := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i
    let pj := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let szi := (c.acctOrEmpty (metas[i]'hi).key).data.size
    let szj := (c.acctOrEmpty (metas[j]'hj).key).data.size
    pi.toNat + 88 + szi + 10240 ≤ pj.toNat ∨ pj.toNat + 88 + szj + 10240 ≤ pi.toNat := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hndi
  have hJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hL : (txAccSpecs c metas signers).length = metas.length := txAccSpecs_length c metas signers
  have hD := hv.slots_disjoint (i := i) (j := j) (by omega) (by omega) hne
  have hSi : ((txAccSpecs c metas signers)[i]'(by omega)).stride.toNat ≥ 88 + (c.acctOrEmpty (metas[i]'hi).key).data.size + 10240 := by
    have hV := hv.slotsValid i (by omega); unfold ValidAccSlot at hV; simp only [hndi, Bool.false_eq_true, ↓reduceIte] at hV
    have hBnd := accStride_bounds _ hV.2.2.2.2.2.2.2.2
    have hDl : ((txAccSpecs c metas signers)[i]'(by omega)).dataLen.toNat = (c.acctOrEmpty (metas[i]'hi).key).data.size := by
      have hSm := hB.2.1 (metas[i]'hi) (List.getElem_mem hi)
      rw [(txAccSpecs_nonDup_fields c metas signers hi hndi).2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
    unfold SerializedAccSpec.stride; simp only [hndi, Bool.false_eq_true, ↓reduceIte]
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hSj : ((txAccSpecs c metas signers)[j]'(by omega)).stride.toNat ≥ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240 := by
    have hV := hv.slotsValid j (by omega); unfold ValidAccSlot at hV; simp only [hndj, Bool.false_eq_true, ↓reduceIte] at hV
    have hBnd := accStride_bounds _ hV.2.2.2.2.2.2.2.2
    have hDl : ((txAccSpecs c metas signers)[j]'(by omega)).dataLen.toNat = (c.acctOrEmpty (metas[j]'hj).key).data.size := by
      have hSm := hB.2.1 (metas[j]'hj) (List.getElem_mem hj)
      rw [(txAccSpecs_nonDup_fields c metas signers hj hndj).2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)]
    unfold SerializedAccSpec.stride; simp only [hndj, Bool.false_eq_true, ↓reduceIte]
    have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  rcases hD with d | d
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem not_in_other_slot_data
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {x : UInt64} {szJ : Nat}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size) x)
    (hFitJ : szJ ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) szJ x := fun hxj => by
  have hD := slot_disj_span_of_ne (progId := progId) hB hi hj hne hndi hndj
  have hJ := serializeTx_slot_info c metas signers ix progId hB hj hndj
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hJ.2.1; omega)
  unfold inSpanNat at hx hxj; rw [hDN] at hxj
  rcases hD with d | d <;> omega

theorem not_in_other_slot_full
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length)
    (hne : i ≠ j)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndj : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    {x : UInt64} {szJ : Nat}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (88 + (c.acctOrEmpty (metas[i]'hi).key).data.size) x)
    (hFitJ : szJ ≤ 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size + 10240) :
    ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) szJ x := fun hxj => by
  have hD := slot_disj_span_of_ne (progId := progId) hB hi hj hne hndi hndj
  unfold inSpanNat at hx hxj; rcases hD with d | d <;> omega

private theorem not_in_own_data_of_hdr
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {i : Nat} (hi : i < metas.length)
    (hndi : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    {x : UInt64} {sz : Nat}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80) 8 x) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)) sz x := fun hxd => by
  have hI := serializeTx_slot_info c metas signers ix progId hB hi hndi
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) (by have := hI.2.1; omega)
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 40 := by
    rw [u64_add_nw (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i).toNat + 80 := by
    rw [u64_add_nw (by have := hI.2.1; have : (80 : UInt64).toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  unfold inSpanNat at hxd; rw [hDN] at hxd
  rcases hx with h1 | h2
  · unfold inSpanNat at h1; rw [h40] at h1; omega
  · unfold inSpanNat at h2; rw [h80] at h2; omega

/-- Helper: in any `serializeTx` state where `p` is a non-dup `MAGIC_PORTFOLIO` slot `j`,
    every address in `p + 40..71`, `p + 80..87`, `dataPtr p + 0..3`, or `legPtrAt (dataPtr p) slotB`
    lies inside `[p, p + 88 + PflOff.size)` and has `ACC_MEM_LO ≤ x`. -/
private theorem pfl_prot_in_slot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat)
    {slotB : Nat} (hSlotB : slotB < MAX_LEGS.toNat) {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
          inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x ∨
          inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) PflOff.legStride.toNat x) :
    ACC_MEM_LO.toNat ≤ x.toNat ∧
    inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hLo : ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat := hI.1
  have hPHi := hI.2.1
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
    rw [u64_add_nw (by have : (40 : UInt64).toNat = 40 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := by
    rw [u64_add_nw (by have : (80 : UInt64).toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hDN, ← hSz]; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hLpN := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
  rw [hSlU, hDN] at hLpN
  have hIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
    rw [hSz]; unfold inSpanNat at hx ⊢
    rcases hx with h1 | h2 | h3 | h4
    · rw [h40] at h1; have : PflOff.size.toNat = 976 := rfl; omega
    · rw [h80] at h2; have : PflOff.size.toNat = 976 := rfl; omega
    · rw [hDN] at h3; have : PflOff.size.toNat = 976 := rfl; omega
    · rw [hLpN] at h4; unfold legByteOff at h4; rw [show PflOff.legStride.toNat = 104 from rfl] at h4
      have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  exact ⟨by unfold inSpanNat at hIn; omega, hIn⟩

/-- Helper: `x` in protected portfolio set `{owner, dataLen, magic, leg[slotB]}` is NEVER in `inPflHdr4 (dataPtr p)`! -/
private theorem pfl_prot_not_in_hdr4
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat)
    {slotB : Nat} (hSlotB : slotB < MAX_LEGS.toNat) {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
          inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x ∨
          inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) PflOff.legStride.toNat x) :
    ¬ inPflHdr4 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) x := fun hh => by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
    rw [u64_add_nw (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := by
    rw [u64_add_nw (by have := hI.2.1; have : (80 : UInt64).toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hDN, ← hSz]; have := hI.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hLpN := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
  rw [hSlU] at hLpN
  unfold inPflHdr4 at hh
  rcases hx with h1 | h2 | h3 | h4
  · unfold inSpanNat at h1; rw [h40] at h1; omega
  · unfold inSpanNat at h2; rw [h80] at h2; omega
  · unfold inSpanNat at h3; omega
  · unfold inSpanNat at h4; rw [hLpN] at h4; unfold legByteOff at h4; omega

/-- Helper: `x` in protected portfolio set `{owner, dataLen, magic, leg[slotB]}` is NEVER in `leg[slotR]` when `slotR ≠ slotB`! -/
private theorem pfl_prot_not_in_other_leg
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat)
    {slotB : Nat} (hSlotB : slotB < MAX_LEGS.toNat) {slotR : UInt64} (hSlotR : slotR.toNat < MAX_LEGS.toNat)
    (hNe : slotR.toNat ≠ slotB) {x : UInt64}
    (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
          inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
          inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x ∨
          inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) PflOff.legStride.toNat x) :
    ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) slotR) PflOff.legStride.toNat x := fun hl => by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have h40 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 40 := by
    rw [u64_add_nw (by have := hI.2.1; have : (40 : UInt64).toNat = 40 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have h80 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 80 := by
    rw [u64_add_nw (by have := hI.2.1; have : (80 : UInt64).toNat = 80 := rfl; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)]; rfl
  have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hDN, ← hSz]; have := hI.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hLpR := legPtrAt_toNat hPNW hSlotR
  have hLpB := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
  rw [hSlU] at hLpB
  unfold inSpanNat at hl; rw [hLpR] at hl; unfold legByteOff at hl
  have hH : PflOff.headerSize.toNat = 144 := rfl; have hS : PflOff.legStride.toNat = 104 := rfl
  rcases hx with h1 | h2 | h3 | h4
  · unfold inSpanNat at h1; rw [h40] at h1; omega
  · unfold inSpanNat at h2; rw [h80] at h2; omega
  · unfold inSpanNat at h3; omega
  · unfold inSpanNat at h4; rw [hLpB] at h4; unfold legByteOff at h4; rw [hH, hS] at h4 hl; omega

/-! ### Compiled Per-Op P1 Other-Leg Frame Lemmas (Ops 6, 7, 10, 11, 12, 13, 15, 17, 23) -/

theorem op6_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleDepositCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl ownerTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧
      UserSecurity.AccInTx n dex s ownerTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem ownerTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr ownerTok) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pfl) x →
        ¬ inSpanNat ownerTok 253 x → ¬ inSpanNat vaultPda 253 x → s'.mem x = s.mem x) := by
  unfold Program.handleDepositCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, ownerTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨ndDex, ndPfl, ndOwn, ndOT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, hROwn, hROT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h9; subst s9
  obtain ⟨amt, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h11; subst s11
  obtain ⟨dec, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have ⟨hOwnLo, hOwnHi⟩ := (hWf n dex ix progId hP0).1 owner hROwn ndOwn
  have ⟨hOTLo, hOTHi⟩ := (hWf n dex ix progId hP0).1 ownerTok hROT ndOT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hCpiRes := ChainSplLaws.defaultCpi_tokenTransferChecked_general_ok tokProg ownerTok mint vaultPda owner amt dec s s13
    hCpi (by omega) hSpHi hTokLo (by omega) hOTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    hMintLo (by omega) hVpLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega) hOwnLo (by omega) hTokId h13
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by
    rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by
    rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPflLen; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  let R : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inPflHdr4 (AccountView.dataPtr pfl) x
  have hTail : CpiFreeSpec R 0 (do
      Program.addU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
      Program.addU64At (AccountView.dataPtr dex) DexOff.totalCapital amt
      Program.addU64At (AccountView.dataPtr pfl) PflOff.capital amt
      log64 EvtTag.deposit (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt (← loadU64 (AccountView.dataPtr pfl) PflOff.capital) 0) :=
    cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ hx => Or.inl hx) fun _ =>
    cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ hx => Or.inl hx) fun _ =>
    cfs_bind0 (cfs_addU64At_hdr4 hPNW (by decide) fun _ hx => Or.inr hx) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_log64 _ _ _ _ _
  have hSp13 : s13.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hCpiRes.2.2.1, u64_sub_nw (by have : (376 : UInt64).toNat = 376 := rfl; omega)]; omega
  have ⟨_, _, _, _, hM2⟩ := hTail.2 s13 () s' (Nat.zero_le _) hSp13 k
  exact ⟨n, dex, pfl, ownerTok, vaultPda, ix, progId, hP0, hRDex, hRPfl, hROT, hRVp, ndDex, ndPfl, ndOT, ndVp,
    hDexLen, hPflLen, hCpiRes.2.2.2.1, hCpiRes.2.2.2.2.1, fun x hx hND hNP hNOT hNVp =>
    (hM2 x hx (fun hr => hr.elim hND hNP)).trans (hCpiRes.2.2.2.2.2.2.2.1 x hx hNOT hNVp)⟩

theorem ite_ok_elim {c : Prop} [Decidable c] {α : Type} {m1 m2 : SolanaM α}
    {s s' : SvmState} {a : α} (h : (if c then m1 else m2) s = .ok a s') :
    (c ∧ m1 s = .ok a s') ∨ (¬ c ∧ m2 s = .ok a s') := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] at h
  · exact Or.inl ⟨hc, h⟩
  · exact Or.inr ⟨hc, h⟩

private theorem ite_bind_ok_elim {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) {f : α → SolanaM β} {st st' : SvmState} {v : β}
    (h : (if c then a >>= f else b >>= f) st = .ok v st') :
    ∃ x sMid, (a st = .ok x sMid ∨ b st = .ok x sMid) ∧ f x sMid = .ok v st' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; obtain ⟨x, sMid, h1, h2⟩ := bind_ok_elim h; exact ⟨x, sMid, Or.inl h1, h2⟩
  · simp only [hc, ↓reduceIte] at h; obtain ⟨x, sMid, h1, h2⟩ := bind_ok_elim h; exact ⟨x, sMid, Or.inr h1, h2⟩

private theorem ite_then_bind_ok_elim {β : Type} {c : Prop} [Decidable c] (a : SolanaM Unit) {f : Unit → SolanaM β} {st st' : SvmState} {v : β}
    (h : (if c then a >>= f else f ()) st = .ok v st') :
    ∃ sMid, (a st = .ok () sMid ∨ sMid = st) ∧ f () sMid = .ok v st' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; obtain ⟨_, sMid, h1, h2⟩ := bind_ok_elim h; exact ⟨sMid, Or.inl h1, h2⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨st, Or.inr rfl, h⟩

private theorem ite_then_bind2_ok_elim {β : Type} {c : Prop} [Decidable c] (a1 a2 : SolanaM Unit) {f : Unit → SolanaM β} {st st' : SvmState} {v : β}
    (h : (if c then a1 >>= fun _ => a2 >>= f else f ()) st = .ok v st') :
    ∃ sMid, ((∃ s1, a1 st = .ok () s1 ∧ a2 s1 = .ok () sMid) ∨ sMid = st) ∧ f () sMid = .ok v st' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h
    obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; obtain ⟨_, sMid, h2, h⟩ := bind_ok_elim h
    exact ⟨sMid, Or.inl ⟨s1, h1, h2⟩, h⟩
  · simp only [hc, ↓reduceIte] at h; exact ⟨st, Or.inr rfl, h⟩

theorem op7_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler)
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleWithdrawCollateral input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl destTok vaultPda : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧
      UserSecurity.AccInTx n dex s destTok ∧ UserSecurity.AccInTx n dex s vaultPda ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem destTok = ABI.nonDupMarker ∧ s.mem vaultPda = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pfl) x →
        ¬ inSpanNat vaultPda 253 x → ¬ inSpanNat destTok 253 x → s'.mem x = s.mem x) := by
  unfold Program.handleWithdrawCollateral at hCall
  obtain ⟨⟨dex, pfl, owner, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict7_ok_pure h0; subst s0
  obtain ⟨ndDex, ndPfl, ndOwn, ndDT, ndMint, ndVp, ndTok⟩ := parseStrict7_nonDup h0
  obtain ⟨n, hP0, hRDex, hRPfl, hROwn, hRDT, hRMint, hRVp, hRTok⟩ := UserSecurity.parseStrict7_reach h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h10; subst s10
  obtain ⟨amt, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h12; subst s12
  obtain ⟨curSlot, s13, h13, k⟩ := bind_ok_elim k
  have ⟨hC13, _, hLe13, hDr13, hM13⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot s13 (by omega) hSpHi h13
  obtain ⟨nAcc, s14, h14, k⟩ := bind_ok_elim k; unfold numAccounts at h14; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure h14; subst s14
  have ⟨trStart, k⟩ : ∃ trStart : Ptr,
      (do
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 progId; storeU64 freshCtx 8 0; storeU64 freshCtx 16 0
        storeU64 freshCtx 24 trStart; storeU64 freshCtx 32 (if nAcc > 7 then nAcc - 7 else 0)
        Program.checkAllLegsFreshLoop (AccountView.dataPtr pfl) freshCtx curSlot 0 true
        let freeCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
        let remFree ← checkedSub64 freeCap amt PErr.insufficientFunds
        let totCap ← checkedAdd64 remFree (← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm)
        SolanaM.require (totCap >= (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm)) PErr.insufficientMargin
        storeU64 (AccountView.dataPtr pfl) PflOff.capital remFree
        Program.subU64At (AccountView.dataPtr dex) DexOff.totalCapital amt
        Program.subU64At (AccountView.dataPtr dex) DexOff.vaultBalance amt
        let dec ← loadU8 (AccountView.dataPtr dex) DexOff.decimals
        let bump ← loadU8 (AccountView.dataPtr dex) DexOff.vaultBump
        LeanSVM.CPI.tokenTransferCheckedSigned tokProg vaultPda mint destTok vaultPda amt dec TAG_DEX_VAULT (AccountView.keyPtr dex) bump
        log64 EvtTag.withdraw (← loadU64 (AccountView.dataPtr pfl) PflOff.portfolioId) amt remFree 0) s13 = .ok () s' := by
    rcases ite_ok_elim k with ⟨_, hBr⟩ | ⟨_, hBr⟩
    · obtain ⟨trStart, s15, h15, k⟩ := bind_ok_elim hBr; have _ := UserSecurity.nextCursor_ok_pure h15; subst s15; exact ⟨trStart, k⟩
    · obtain ⟨_, s15, h15, k⟩ := bind_ok_elim hBr; cases h15; exact ⟨0, k⟩
  obtain ⟨fc, s18, h18, k⟩ := bind_ok_elim k
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hFcBnd : fc = s18.stackSp ∧ s18.stackSp.toNat = s13.stackSp.toNat - 40 ∧ s18.mem = s13.mem ∧ s18.cpiHandler = s13.cpiHandler := by
    unfold stackAlloc rawStackAlloc at h18; dsimp only at h18; cases h18
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl40]; omega), hAl40], rfl, rfl⟩
  have hFcLt : fc.toNat + 40 ≤ ACC_MEM_LO.toNat := by
    rw [hFcBnd.1, hFcBnd.2.1]; have : STACK_MEM_HI.toNat = 0x300000000 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have ⟨hDTLo, hDTHi⟩ := (hWf n dex ix progId hP0).1 destTok hRDT ndDT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint
  have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp
  have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by
    rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by
    rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPflLen; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  let R7 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inPflHdr4 (AccountView.dataPtr pfl) x
  have hWrSt : ∀ (st st' : SvmState) (off v : UInt64), off.toNat + 8 ≤ 40 →
      st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      storeU64 fc off v st = .ok () st' →
      st'.cpiHandler = st.cpiHandler ∧ st'.stackSp = st.stackSp ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R7 x → st'.mem x = st.mem x := fun st st' off v hoff hSpSt hS => by
    have ⟨hC, _, h1, h2, h3⟩ := (cfs_storeU64_stack (R := R7) (base := fc) (off := off) (v := v) (by omega)).2 st () st' (Nat.zero_le _) hSpSt hS
    exact ⟨hC, UInt64.toNat_inj.mp (by omega), h3⟩
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have ⟨hC19, hSp19, hM19⟩ := hWrSt s18 s19 0 progId (by decide) (by omega) h19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨hC20, hSp20, hM20⟩ := hWrSt s19 s20 8 0 (by decide) (by rw [hSp19]; omega) h20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨hC21, hSp21, hM21⟩ := hWrSt s20 s21 16 0 (by decide) (by rw [hSp20, hSp19]; omega) h21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have ⟨hC22, hSp22, hM22⟩ := hWrSt s21 s22 24 trStart (by decide) (by rw [hSp21, hSp20, hSp19]; omega) h22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨hC23, hSp23, hM23⟩ := hWrSt s22 s23 32 _ (by decide) (by rw [hSp22, hSp21, hSp20, hSp19]; omega) h23
  obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k
  have ⟨hC24, _, hLe24, hDr24, hM24⟩ := (cfs_checkAllLegsFreshLoop (R := R7) (AccountView.dataPtr pfl) fc curSlot true 8 0 (by decide)).2 s23 () s24
    (by rw [hSp23, hSp22, hSp21, hSp20, hSp19]; omega) (by rw [hSp23, hSp22, hSp21, hSp20, hSp19]; omega) h24
  rw [hSp23, hSp22, hSp21, hSp20, hSp19] at hLe24 hDr24
  obtain ⟨freeCap, s25, h25, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h25; subst s25
  obtain ⟨remFree, s26, h26, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedSub64_ok_pure h26; subst s26
  obtain ⟨tl, s27, h27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h27; subst s27
  obtain ⟨tc, s28, h28, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure h28; subst s28
  obtain ⟨ti, s29, h29, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h29; subst s29
  obtain ⟨_, s30, h30, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h30; subst s30
  obtain ⟨_, s31, h31, k⟩ := bind_ok_elim k
  have ⟨hC31, _, hLe31, hDr31, hM31⟩ := (cfs_storeU64_hdr4 hPNW (by decide) (R := R7) fun _ hx => Or.inr hx).2 s24 () s31 (Nat.zero_le _) (by omega) h31
  obtain ⟨_, s32, h32, k⟩ := bind_ok_elim k
  have ⟨hC32, _, hLe32, hDr32, hM32⟩ := (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (R := R7) fun _ hx => Or.inl hx).2 s31 () s32 (Nat.zero_le _) (by omega) h32
  obtain ⟨_, s33, h33, k⟩ := bind_ok_elim k
  have ⟨hC33, _, hLe33, hDr33, hM33⟩ := (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) (R := R7) fun _ hx => Or.inl hx).2 s32 () s33 (Nat.zero_le _) (by omega) h33
  obtain ⟨dec, s34, h34, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h34; subst s34
  obtain ⟨bump, s35, h35, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h35; subst s35
  have hC27 : s33.cpiHandler = s13.cpiHandler :=
    ((((((((hC33.trans hC32).trans hC31).trans hC24).trans hC23).trans hC22).trans hC21).trans hC20).trans hC19).trans hFcBnd.2.2.2
  have hLe27 : s33.stackSp.toNat ≤ s18.stackSp.toNat := by omega
  have hDr27 : s18.stackSp.toNat - s33.stackSp.toNat ≤ 192 := by omega
  have hM27 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R7 x → s33.mem x = s13.mem x := fun x hx hnr =>
    ((((((((hM33 x hx hnr).trans (hM32 x hx hnr)).trans (hM31 x hx hnr)).trans (hM24 x hx hnr)).trans (hM23 x hx hnr)).trans (hM22 x hx hnr)).trans (hM21 x hx hnr)).trans (hM20 x hx hnr)).trans ((hM19 x hx hnr).trans (congrFun hFcBnd.2.2.1 x))
  obtain ⟨_, s36, hCpiCall, kLog⟩ := bind_ok_elim k
  have hLogM : s'.mem = s36.mem := by
    obtain ⟨_, a1, ha1, kLog⟩ := bind_ok_elim kLog; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
    exact (UserSecurity.log64_ok_pure kLog).1
  have hPreMemEq : ∀ a : AccountView, UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
      ∀ x, inSpanNat a 88 x → s33.mem x = s.mem x := fun a hIn hNd x hx => by
    have ⟨hALo, hAHi⟩ := (hWf n dex ix progId hP0).1 a hIn hNd
    have hDD := ChainOpSplSwaps.dataPtr_toNat (a := dex) (by omega)
    have hPD := ChainOpSplSwaps.dataPtr_toNat (a := pfl) (by omega)
    have hND : ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x := fun hd => by
      by_cases hEq : a = dex
      · subst hEq; unfold inSpanNat at hx hd; rw [hDD] at hd; omega
      · have hD1 := (hWf n dex ix progId hP0).2 a dex hIn hRDex hNd ndDex hEq
        unfold inSpanNat at hx hd; rw [hDD] at hd; rw [hDexLen] at hD1; rcases hD1.2 with d | d <;> omega
    have hNP : ¬ inPflHdr4 (AccountView.dataPtr pfl) x := fun hp => by
      by_cases hEq : a = pfl
      · subst hEq; unfold inSpanNat at hx; unfold inPflHdr4 at hp; rw [hPD] at hp; omega
      · have hD2 := (hWf n dex ix progId hP0).2 a pfl hIn hRPfl hNd ndPfl hEq
        unfold inSpanNat at hx; unfold inPflHdr4 at hp; rw [hPD] at hp; rw [hPflLen] at hD2
        have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; rcases hD2.2 with d | d <;> omega
    exact (hM27 x (by unfold inSpanNat at hx; omega) (fun hr => hr.elim hND hNP)).trans (hM13 x (by unfold inSpanNat at hx; omega) id)
  have hTokEq27 : LeanSVM.Verify.readPubkey s33 (AccountView.keyPtr tokProg) = splTokenProgId := by
    rw [← hTokId]; have hK := ChainOpSplSwaps.keyPtr_toNat (a := tokProg) (by omega)
    exact ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := s33) (s2 := s) (by rw [hK]; omega) (by rw [hK]; omega)
      (fun x _ hx => hPreMemEq tokProg hRTok ndTok x ⟨by unfold inSpanNat at hx; rw [hK] at hx; omega, by unfold inSpanNat at hx; rw [hK] at hx; omega⟩)
  have hCpiRes := ChainSplLaws.defaultCpi_tokenTransferCheckedSigned_general_ok tokProg vaultPda mint destTok vaultPda amt dec TAG_DEX_VAULT
    (AccountView.keyPtr dex) bump s33 s36 (hC27.trans (hC13.trans hCpi)) (by omega) (by omega)
    hTokLo (by omega) hVpLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    hMintLo (by omega) hDTLo (by have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
    hVpLo (by omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) (by rw [ChainOpSplSwaps.keyPtr_toNat (by omega)]; omega) hTokEq27 hCpiCall
  have hVpOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr vaultPda) = splTokenProgId := by
    rw [← hCpiRes.2.2.2.1]; have hO := ChainOpSplSwaps.ownerPtr_toNat (a := vaultPda) (by omega)
    exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := s33) (s2 := s) (by rw [hO]; omega) (by rw [hO]; omega)
      (fun x _ hx => hPreMemEq vaultPda hRVp ndVp x ⟨by unfold inSpanNat at hx; rw [hO] at hx; omega, by unfold inSpanNat at hx; rw [hO] at hx; omega⟩)).symm
  have hDTOwn : LeanSVM.Verify.readPubkey s (AccountView.ownerPtr destTok) = splTokenProgId := by
    rw [← hCpiRes.2.2.2.2.1]; have hO := ChainOpSplSwaps.ownerPtr_toNat (a := destTok) (by omega)
    exact (ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := s33) (s2 := s) (by rw [hO]; omega) (by rw [hO]; omega)
      (fun x _ hx => hPreMemEq destTok hRDT ndDT x ⟨by unfold inSpanNat at hx; rw [hO] at hx; omega, by unfold inSpanNat at hx; rw [hO] at hx; omega⟩)).symm
  exact ⟨n, dex, pfl, destTok, vaultPda, ix, progId, hP0, hRDex, hRPfl, hRDT, hRVp, ndDex, ndPfl, ndDT, ndVp,
    hDexLen, hPflLen, hVpOwn, hDTOwn, fun x hx hND hNP hNVp hNDT => by
      rw [hLogM]; exact ((hCpiRes.2.2.2.2.2.2.1 x hx hNVp hNDT).trans (hM27 x hx (fun hr => hr.elim hND hNP))).trans (hM13 x hx id)⟩

private theorem op10_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleRefreshLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s pfl ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pfl) x →
        ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x →
        s'.mem x = s.mem x) := by
  unfold Program.handleRefreshLeg at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨hn3B, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  have hn3 : 3 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn3B)
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2
  obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨ndDex, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨ndMkt, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨ndPfl, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h14; subst s14
  obtain ⟨st, s15, h15, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨curSlot, sClk, hClk, k⟩ := bind_ok_elim k
  have ⟨_, _, hLeC, hDrC, hMC⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  obtain ⟨mid, s18, h18, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h18; subst s18
  obtain ⟨slotIdx, s19, h19, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h19; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim h20; subst s20
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨_, hMkEqC⟩ := ChainOpSplSwaps.requireKeyEq_ok h21; subst s21
  have hRDex : UserSecurity.AccInTx n dex s dex := ⟨0, by omega, .zero⟩
  have hRMkt : UserSecurity.AccInTx n dex s mkt := ⟨1, by omega, .next .zero h2⟩
  have hRPfl : UserSecurity.AccInTx n dex s pfl := ⟨2, by omega, .next (.next .zero h2) h3⟩
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId h0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId h0).1 mkt hRMkt ndMkt
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId h0).1 pfl hRPfl ndPfl
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hMktLen; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPflLen; omega
  have hLNW := legPtrAt_nw hPNW hSlLt
  have hMkEqS : LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hLpN := legPtrAt_toNat hPNW hSlLt
    have hOff := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    have hK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
    have h1 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hOff, hLpN, ChainOpSplSwaps.dataPtr_toNat (by omega)]; unfold legByteOff; omega) (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hMC x hx id)
    have h2 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hK]; omega) (by rw [hK]; omega) (fun x hx _ => hMC x hx id)
    exact h1.symm.trans (hMkEqC.symm.trans h2)
  let R : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x ∨
    inPflHdr4 (AccountView.dataPtr pfl) x ∨
    inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x
  have hD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hH : ∀ x, inPflHdr4 (AccountView.dataPtr pfl) x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hL : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr hx))
  have hTail : CpiFreeSpec R 56 (do
      let optFlag ← if ix.len >= 2 then loadU8 ix.ptr 1 else pure 0
      if optFlag == 2 then do
        let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
        let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr pfl) PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot
      else do
        let forceHaircut := optFlag != 0
        if forceHaircut then do
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor pfl
          Program.requireNonDup owner; Program.requireSigner owner
          Program.requireKeyEq (AccountView.keyPtr owner) (AccountView.dataPtr pfl + PflOff.owner) PErr.ownerMismatch
          SolanaM.require ((← loadU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis) == 0) PErr.nonzeroState
        let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot forceHaircut false
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx) := by
    have hOpt : ∀ optFlag : UInt8, CpiFreeSpec R 56 (if optFlag == 2 then do
        let lp := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx
        let side ← loadU8 lp LegOff.side; let rawB ← loadU64 lp LegOff.rawBasis
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.positionHealthy
        let kSide ← loadU64 (AccountView.dataPtr mkt) (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort)
        let entryK ← loadU64 lp LegOff.entryK
        SolanaM.require (entryK > kSide) PErr.positionHealthy
        let loss ← Program.mulDiv64CeilSat rawB (entryK - kSide) POS_SCALE
        let avail1 ← checkedAdd64 (← loadU64 lp LegOff.posPnl) (← loadU64 (AccountView.dataPtr pfl) PflOff.capital)
        let availTot ← checkedAdd64 avail1 (← loadU64 lp LegOff.lockedMm)
        SolanaM.require (loss > availTot) PErr.positionHealthy
        storeU8 lp LegOff.bankruptMark 1; storeU64 lp LegOff.lastRefreshSlot curSlot
      else do
        let forceHaircut := optFlag != 0
        if forceHaircut then do
          SolanaM.require (n >= 4) Err.notEnoughAccountKeys
          let owner ← AccountView.nextCursor pfl
          Program.requireNonDup owner; Program.requireSigner owner
          Program.requireKeyEq (AccountView.keyPtr owner) (AccountView.dataPtr pfl + PflOff.owner) PErr.ownerMismatch
          SolanaM.require ((← loadU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis) == 0) PErr.nonzeroState
        let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot forceHaircut false
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx) := fun optFlag =>
      cfs_ite
        (fun _ => cfs_have <| cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
          cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
          cfs_bind0 (cfs_require _ _) fun _ => cfs_bind_le (d1 := 8) (d2 := 48) (by omega) (cfs_mulDiv64CeilSat _ _ _) fun _ =>
          cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ =>
          cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedAdd64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
          cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hL) fun _ =>
          cfs_le (d1 := 0) (d2 := 48) (by omega) (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hL))
        (fun _ => cfs_have <|
          have hSet : CpiFreeSpec R 56 (do
              let _ ← Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot (optFlag != 0) false
              Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx) :=
            cfs_bind_le (d1 := 56) (d2 := 0) (by omega) (cfs_settleAndRefreshLeg_hdr_leg (optFlag != 0) false hDNW hMNW hPNW hSlLt hD hM hH hL) fun _ =>
            cfs_freeLegIfEmpty_hdr_leg hPNW hSlLt hH hL
          cfs_have <| cfs_ite
            (fun _ => cfs_bind0 (cfs_require _ _) fun _ => cfs_bind0 (cfs_nextCursor _) fun _ =>
              cfs_bind0 (cfs_requireNonDup _) fun _ => cfs_bind0 (cfs_requireSigner _) fun _ =>
              cfs_bind0 (cfs_requireKeyEq _ _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
              cfs_bind0 (cfs_require _ _) fun _ => hSet)
            (fun _ => hSet))
    exact cfs_have (cfs_ite (fun _ => cfs_bind0 (cfs_loadU8 _ _) hOpt) fun _ => cfs_bind0 (cfs_pure 0) hOpt)
  have ⟨_, _, _, _, hM2⟩ := hTail.2 sClk () s' (by omega) (by omega) k
  exact ⟨n, dex, mkt, pfl, ix, progId, slotIdx, h0, hRDex, hRMkt, hRPfl, ndDex, ndMkt, ndPfl,
    hDexLen, hMktLen, hPflLen, hSlLt, hMkEqS, fun x hx hND hNM hNH hNL =>
    (hM2 x hx (fun hr => by rcases hr with a | b | c | d; exact hND a; exact hNM b; exact hNH c; exact hNL d)).trans (hMC x hx id)⟩

private theorem op13_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hSpLo : 256 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleClearDeadLeg input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s pfl ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pfl) x →
        ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x →
        s'.mem x = s.mem x) := by
  unfold Program.handleClearDeadLeg at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨ndDex, ndMkt, ndPfl⟩ := parseStrict3_nonDup h0
  obtain ⟨n, hP0, _, _, hRDex, hRMkt, hRPfl⟩ := UserSecurity.parseStrict3_reach h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  obtain ⟨curSlot, sClk, hClk, k⟩ := bind_ok_elim k
  have ⟨_, _, hLeC, hDrC, hMC⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  obtain ⟨mid, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h12; subst s12
  obtain ⟨slotIdx, s13, h13, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have ⟨_, hMkEqC⟩ := ChainOpSplSwaps.requireKeyEq_ok h15; subst s15
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hMktLen; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPflLen; omega
  have hLNW := legPtrAt_nw hPNW hSlLt
  have hMkEqS : LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) := by
    have hLpN := legPtrAt_toNat hPNW hSlLt
    have hOff := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    have hK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
    have h1 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hOff, hLpN, ChainOpSplSwaps.dataPtr_toNat (by omega)]; unfold legByteOff; omega) (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hMC x hx id)
    have h2 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hK]; omega) (by rw [hK]; omega) (fun x hx _ => hMC x hx id)
    exact h1.symm.trans (hMkEqC.symm.trans h2)
  let R : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x ∨
    inPflHdr4 (AccountView.dataPtr pfl) x ∨
    inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x
  have hD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hH : ∀ x, inPflHdr4 (AccountView.dataPtr pfl) x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hL : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr hx))
  obtain ⟨side, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha1; subst a1
  obtain ⟨rawB, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe4, hDr4, hM4⟩ := (cfs_settleAndRefreshLeg_hdr_leg false true hDNW hMNW hPNW hSlLt hD hM hH hL).2 sClk _ a4 (by omega) (by omega) ha4
  have hEndCfs : CpiFreeSpec R 40 (do
      storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
      storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis 0
      Program.subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
      Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
      Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
      if (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0 &&
         (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
        storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0) :=
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hL) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hL) fun _ =>
    cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind_le (d1 := 40) (d2 := 0) (by omega) (cfs_syncLegMargins_hdr_leg hPNW hSlLt hH hL) fun _ =>
    cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hPNW hSlLt hH hL) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_ite (fun _ => cfs_storeU8_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ => cfs_pure ()
  have hSideCfs : ∀ (oiOff rawOff adlOff : UInt64),
      rawOff.toNat + 8 ≤ MktOff.size.toNat → adlOff.toNat + 8 ≤ MktOff.size.toNat →
      CpiFreeSpec R 48 (do
        SolanaM.require ((← loadU64 (AccountView.dataPtr mkt) oiOff) == 0) PErr.nonzeroOi
        let r' ← checkedSub64 (← loadU64 (AccountView.dataPtr mkt) rawOff) rawB
        storeU64 (AccountView.dataPtr mkt) rawOff r'
        let __r ← storeU64 (AccountView.dataPtr mkt) adlOff (← Program.deriveAdlU64 0 r')
        (fun _ => do
          storeU8 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.side SIDE_FLAT
          storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.rawBasis 0
          Program.subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1
          Program.syncLegMargins (AccountView.dataPtr mkt) (AccountView.dataPtr pfl) slotIdx curSlot
          Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
          if (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisLong) == 0 && (← loadU64 (AccountView.dataPtr mkt) MktOff.rawBasisShort) == 0 &&
             (← loadU64 (AccountView.dataPtr mkt) MktOff.totalPosPnl) == 0 then
            storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0) __r) := fun oiOff rawOff adlOff hRF hAF =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_bind0 (cfs_checkedSub64 _ _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW hRF hM) fun _ =>
    cfs_bind_le (d1 := 8) (d2 := 40) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW hAF hM) fun _ => hEndCfs
  have hM5 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = a4.mem x :=
    ((cfs_have (cfs_ite
      (fun _ => hSideCfs MktOff.oiLong MktOff.rawBasisLong MktOff.adlLong (by decide) (by decide))
      (fun _ => hSideCfs MktOff.oiShort MktOff.rawBasisShort MktOff.adlShort (by decide) (by decide)))).2
      a4 () s' (by omega) (by omega) k).2.2.2.2
  exact ⟨n, dex, mkt, pfl, ix, progId, slotIdx, hP0, hRDex, hRMkt, hRPfl, ndDex, ndMkt, ndPfl,
    hDexLen, hMktLen, hPflLen, hSlLt, hMkEqS, fun x hx hND hNM hNH hNL =>
    have hNR : ¬ R x := fun hr => by rcases hr with a | b | c | d; exact hND a; exact hNM b; exact hNH c; exact hNL d
    ((hM5 x hx hNR).trans (hM4 x hx hNR)).trans (hMC x hx id)⟩

private theorem op15_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hSpLo : 512 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleForceClosePair input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pflL pflS : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotL slotS : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧
      UserSecurity.AccInTx n dex s pflL ∧ UserSecurity.AccInTx n dex s pflS ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧
      s.mem pflL = ABI.nonDupMarker ∧ s.mem pflS = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (pflL + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU64 (pflS + ABI.accDataLenOffset) = PflOff.size ∧
      slotL.toNat < MAX_LEGS.toNat ∧ slotS.toNat < MAX_LEGS.toNat ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pflL) slotL + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pflS) slotS + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pflL) x →
        ¬ inPflHdr4 (AccountView.dataPtr pflS) x →
        ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr pflL) slotL) PflOff.legStride.toNat x →
        ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr pflS) slotS) PflOff.legStride.toNat x →
        s'.mem x = s.mem x) := by
  unfold Program.handleForceClosePair at hCall
  obtain ⟨⟨dex, mkt, pflL, pflS, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict4_ok_pure h0; subst s0
  obtain ⟨ndDex, ndMkt, ndPflL, ndPflS⟩ := parseStrict4_nonDup h0
  obtain ⟨n, hP0, hRDex, hRMkt, hRPflL, hRPflS⟩ := UserSecurity.parseStrict4_reach h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyNe_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _, hPLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _, hPSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h14; subst s14
  obtain ⟨curSlot, sClk, hClk, k⟩ := bind_ok_elim k
  have ⟨_, _, hLeC, hDrC, hMC⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha1; subst a1
  obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha2; subst a2
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkedAdd64_ok_pure ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
  obtain ⟨mid, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha5; subst a5
  obtain ⟨slotL, a6, ha6, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha6; subst a6
  obtain ⟨slotS, a7, ha7, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha7; subst a7
  obtain ⟨_, a8, ha8, k⟩ := bind_ok_elim k; have ⟨hSLB, _⟩ := UserSecurity.require_ok_elim ha8; subst a8
  rcases Bool.and_eq_true _ _ |>.mp hSLB with ⟨hLB, hSB⟩
  have hSL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
  have hSS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
  obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; have ⟨_, hMkLC⟩ := ChainOpSplSwaps.requireKeyEq_ok ha9; subst a9
  obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; have ⟨_, hMkSC⟩ := ChainOpSplSwaps.requireKeyEq_ok ha10; subst a10
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hPLLo, hPLHi⟩ := (hWf n dex ix progId hP0).1 pflL hRPflL ndPflL
  have ⟨hPSLo, hPSHi⟩ := (hWf n dex ix progId hP0).1 pflS hRPflS ndPflS
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hMktLen; omega
  have hPLNW : (AccountView.dataPtr pflL).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPLLen; omega
  have hPSNW : (AccountView.dataPtr pflS).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPSLen; omega
  have hLLNW := legPtrAt_nw hPLNW hSL; have hLSNW := legPtrAt_nw hPSNW hSS
  have hMkLift : ∀ (pf : AccountView) (sl : UInt64),
      ACC_MEM_LO.toNat ≤ pf.toNat → (AccountView.dataPtr pf).toNat + PflOff.size.toNat < 2 ^ 64 → sl.toNat < MAX_LEGS.toNat →
      pf.toNat + 88 < 2 ^ 64 →
      LeanSVM.Verify.readPubkey sClk (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey sClk (Program.legPtrAt (AccountView.dataPtr pf) sl + LegOff.market) →
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pf) sl + LegOff.market) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) :=
    fun pf sl hLo hNW hsl hP88 hEqC => by
      have hLpN := legPtrAt_toNat hNW hsl; have hLpHi := legPtrAt_nw hNW hsl
      have hOff := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr pf) sl) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have hK := ChainLift.keyPtr_toNat (a := mkt) (by omega)
      have h1 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hOff, hLpN, ChainLift.dataPtr_toNat hP88]; unfold legByteOff; omega) (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun x hx _ => hMC x hx id)
      have h2 := ChainLift.readPubkey_eq_of_mem_agree (s1 := sClk) (s2 := s) (by rw [hK]; omega) (by rw [hK]; omega) (fun x hx _ => hMC x hx id)
      exact h1.symm.trans (hEqC.symm.trans h2)
  let R := RTrade (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr pflL) (AccountView.dataPtr pflS) slotL slotS
  have hD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hHL : ∀ x, inPflHdr4 (AccountView.dataPtr pflL) x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hHS : ∀ x, inPflHdr4 (AccountView.dataPtr pflS) x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inl hx)))
  have hLL : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pflL) slotL) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have hLS : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pflS) slotS) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hb1; subst b1
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hb2; subst b2
  obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb3; subst b3
  obtain ⟨_, b4, hb4, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe4, hDr4, hM4⟩ := (cfs_settleAndRefreshLeg_hdr_leg false true hDNW hMNW hPLNW hSL hD hM hHL hLL).2 sClk _ b4 (by omega) (by omega) hb4
  obtain ⟨_, b5, hb5, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe5, hDr5, hM5⟩ := (cfs_settleAndRefreshLeg_hdr_leg false true hDNW hMNW hPSNW hSS hD hM hHS hLS).2 b4 _ b5 (by omega) (by omega) hb5
  obtain ⟨rLegL, b6, hb6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb6; subst b6
  obtain ⟨rLegS, b7, hb7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb7; subst b7
  obtain ⟨_, b8, hb8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb8; subst b8
  obtain ⟨eL0, b9, hb9, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe9, hDr9, hM9⟩ := (cfs_legEffectiveQty (R := R) _ _).2 b5 eL0 b9 (by omega) (by omega) hb9
  obtain ⟨eS0, b10, hb10, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe10, hDr10, hM10⟩ := (cfs_legEffectiveQty (R := R) _ _).2 b9 eS0 b10 (by omega) (by omega) hb10
  obtain ⟨oiL, b11, hb11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb11; subst b11
  obtain ⟨oiS, b12, hb12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb12; subst b12
  obtain ⟨_, b13, hb13, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb13; subst b13
  obtain ⟨rMktL, b14, hb14, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb14; subst b14
  obtain ⟨rMktS, b15, hb15, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb15; subst b15
  obtain ⟨redL, b16, hb16, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe16, hDr16, hM16⟩ := (cfs_proportionalRawRedU64 (R := R) _ _ _ _).2 b10 redL b16 (by omega) (by omega) hb16
  obtain ⟨redS, b17, hb17, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe17, hDr17, hM17⟩ := (cfs_proportionalRawRedU64 (R := R) _ _ _ _).2 b16 redS b17 (by omega) (by omega) hb17
  obtain ⟨_, b18, hb18, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb18; subst b18
  obtain ⟨_, b19, hb19, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb19; subst b19
  have hWrM : ∀ (st st' : SvmState) (off v : UInt64), off.toNat + 8 ≤ MktOff.size.toNat →
      st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      storeU64 (AccountView.dataPtr mkt) off v st = .ok () st' →
      st'.stackSp = st.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → st'.mem x = st.mem x := fun st st' off v hF hSpSt hS => by
    have ⟨_, _, h1, h2, h3⟩ := (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW hF hM (v := v)).2 st () st' (Nat.zero_le _) hSpSt hS
    exact ⟨UInt64.toNat_inj.mp (by omega), h3⟩
  have hWrLL : ∀ (st st' : SvmState) (off v : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      storeU64 (Program.legPtrAt (AccountView.dataPtr pflL) slotL) off v st = .ok () st' →
      st'.stackSp = st.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → st'.mem x = st.mem x := fun st st' off v hF hSpSt hS => by
    have ⟨_, _, h1, h2, h3⟩ := (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLLNW) hF hLL (v := v)).2 st () st' (Nat.zero_le _) hSpSt hS
    exact ⟨UInt64.toNat_inj.mp (by omega), h3⟩
  have hWrLS : ∀ (st st' : SvmState) (off v : UInt64), off.toNat + 8 ≤ PflOff.legStride.toNat →
      st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      storeU64 (Program.legPtrAt (AccountView.dataPtr pflS) slotS) off v st = .ok () st' →
      st'.stackSp = st.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → st'.mem x = st.mem x := fun st st' off v hF hSpSt hS => by
    have ⟨_, _, h1, h2, h3⟩ := (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLSNW) hF hLS (v := v)).2 st () st' (Nat.zero_le _) hSpSt hS
    exact ⟨UInt64.toNat_inj.mp (by omega), h3⟩
  obtain ⟨_, b20, hb20, k⟩ := bind_ok_elim k; have ⟨hSp20, hM20⟩ := hWrM b17 b20 MktOff.oiLong _ (by decide) (by omega) hb20
  obtain ⟨_, b21, hb21, k⟩ := bind_ok_elim k; have ⟨hSp21, hM21⟩ := hWrM b20 b21 MktOff.oiShort _ (by decide) (by rw [hSp20]; omega) hb21
  obtain ⟨_, b22, hb22, k⟩ := bind_ok_elim k; have ⟨hSp22, hM22⟩ := hWrM b21 b22 MktOff.rawBasisLong _ (by decide) (by rw [hSp21, hSp20]; omega) hb22
  obtain ⟨_, b23, hb23, k⟩ := bind_ok_elim k; have ⟨hSp23, hM23⟩ := hWrM b22 b23 MktOff.rawBasisShort _ (by decide) (by rw [hSp22, hSp21, hSp20]; omega) hb23
  obtain ⟨aL, b24, hb24, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe24, hDr24, hM24⟩ := (cfs_deriveAdlU64 (R := R) _ _).2 b23 aL b24 (by rw [hSp23, hSp22, hSp21, hSp20]; omega) (by rw [hSp23, hSp22, hSp21, hSp20]; omega) hb24
  obtain ⟨_, b25, hb25, k⟩ := bind_ok_elim k; have ⟨hSp25, hM25⟩ := hWrM b24 b25 MktOff.adlLong _ (by decide) (by rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega) hb25
  obtain ⟨aS, b26, hb26, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe26, hDr26, hM26⟩ := (cfs_deriveAdlU64 (R := R) _ _).2 b25 aS b26 (by rw [hSp25]; rw [hSp23, hSp22, hSp21, hSp20] at hLe24 hDr24; omega) (by rw [hSp25]; rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega) hb26
  obtain ⟨_, b27, hb27, k⟩ := bind_ok_elim k; have ⟨hSp27, hM27⟩ := hWrM b26 b27 MktOff.adlShort _ (by decide) (by rw [hSp25] at hLe26; rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega) hb27
  obtain ⟨_, b28, hb28, k⟩ := bind_ok_elim k; have ⟨hSp28, hM28⟩ := hWrLL b27 b28 LegOff.rawBasis _ (by decide) (by rw [hSp27]; rw [hSp25] at hLe26; rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega) hb28
  obtain ⟨_, b29, hb29, k⟩ := bind_ok_elim k; have ⟨hSp29, hM29⟩ := hWrLS b28 b29 LegOff.rawBasis _ (by decide) (by rw [hSp28, hSp27]; rw [hSp25] at hLe26; rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega) hb29
  have hSp29Lo : 120 ≤ b29.stackSp.toNat := by
    rw [hSp29, hSp28, hSp27]; rw [hSp25] at hLe26 hDr26; rw [hSp23, hSp22, hSp21, hSp20] at hLe24 hDr24; omega
  have hSp29Hi : b29.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hSp29, hSp28, hSp27]; rw [hSp25] at hLe26; rw [hSp23, hSp22, hSp21, hSp20] at hLe24; omega
  obtain ⟨b30, hb30, k⟩ := ite_then_bind2_ok_elim
    (storeU8 (Program.legPtrAt (AccountView.dataPtr pflL) slotL) LegOff.side SIDE_FLAT)
    (Program.subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1) k
  have ⟨hSp30, hM30⟩ : b30.stackSp = b29.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → b30.mem x = b29.mem x := by
    rcases hb30 with ⟨s1, h1, h2⟩ | rfl
    · have ⟨_, _, hLe1, hDr1, hM1⟩ := (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLLNW) (by decide) hLL).2 b29 () s1 (Nat.zero_le _) hSp29Hi h1
      have ⟨_, _, hLe2, hDr2, hM2⟩ := (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM).2 s1 () b30 (Nat.zero_le _) (by omega) h2
      exact ⟨UInt64.toNat_inj.mp (by omega), fun x hx hNR => (hM2 x hx hNR).trans (hM1 x hx hNR)⟩
    · exact ⟨rfl, fun _ _ _ => rfl⟩
  obtain ⟨b31, hb31, k⟩ := ite_then_bind2_ok_elim
    (storeU8 (Program.legPtrAt (AccountView.dataPtr pflS) slotS) LegOff.side SIDE_FLAT)
    (Program.subU64At (AccountView.dataPtr mkt) MktOff.activeLegs 1) k
  have ⟨hSp31, hM31⟩ : b31.stackSp = b30.stackSp ∧ ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → b31.mem x = b30.mem x := by
    rcases hb31 with ⟨s1, h1, h2⟩ | rfl
    · have ⟨_, _, hLe1, hDr1, hM1⟩ := (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLSNW) (by decide) hLS).2 b30 () s1 (Nat.zero_le _) (by rw [hSp30]; exact hSp29Hi) h1
      have ⟨_, _, hLe2, hDr2, hM2⟩ := (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM).2 s1 () b31 (Nat.zero_le _) (by rw [hSp30] at hLe1; omega) h2
      exact ⟨UInt64.toNat_inj.mp (by omega), fun x hx hNR => (hM2 x hx hNR).trans (hM1 x hx hNR)⟩
    · exact ⟨rfl, fun _ _ _ => rfl⟩
  obtain ⟨_, b32, hb32, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe32, hDr32, hM32⟩ := (cfs_syncLegMargins_hdr_leg hPLNW hSL hHL hLL).2 b31 () b32 (by rw [hSp31, hSp30]; omega) (by rw [hSp31, hSp30]; exact hSp29Hi) hb32
  obtain ⟨_, b33, hb33, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe33, hDr33, hM33⟩ := (cfs_syncLegMargins_hdr_leg hPSNW hSS hHS hLS).2 b32 () b33 (by rw [hSp31, hSp30] at hLe32 hDr32; omega) (by rw [hSp31, hSp30] at hLe32; omega) hb33
  obtain ⟨_, b34, hb34, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe34, hDr34, hM34⟩ := (cfs_freeLegIfEmpty_hdr_leg hPLNW hSL hHL hLL).2 b33 () b34 (Nat.zero_le _) (by rw [hSp31, hSp30] at hLe32; omega) hb34
  obtain ⟨_, b35, hb35, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe35, hDr35, hM35⟩ := (cfs_freeLegIfEmpty_hdr_leg hPSNW hSS hHS hLS).2 b34 () b35 (Nat.zero_le _) (by rw [hSp31, hSp30] at hLe32; omega) hb35
  obtain ⟨tp, b36, hb36, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb36; subst b36
  obtain ⟨b37, hb37, k⟩ := ite_then_bind_ok_elim (storeU8 (AccountView.dataPtr mkt) MktOff.deficitMode 0) k
  have hM37 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → b37.mem x = b35.mem x := by
    rcases hb37 with hAct | rfl
    · exact ((cfs_storeU8_in (sz := MktOff.size.toNat) hMNW (by decide) hM).2 b35 () b37 (Nat.zero_le _) (by rw [hSp31, hSp30] at hLe32; omega) hAct).2.2.2.2
    · exact fun _ _ _ => rfl
  unfold log64 at k; cases k
  exact ⟨n, dex, mkt, pflL, pflS, ix, progId, slotL, slotS, hP0, hRDex, hRMkt, hRPflL, hRPflS, ndDex, ndMkt, ndPflL, ndPflS,
    hDexLen, hMktLen, hPLLen, hPSLen, hSL, hSS,
    hMkLift pflL slotL hPLLo hPLNW hSL (by omega) hMkLC,
    hMkLift pflS slotS hPSLo hPSNW hSS (by omega) hMkSC,
    fun x hx hND hNM hNHL hNHS hNLL hNLS =>
      have hNR : ¬ R x := fun hr => by rcases hr with a | b | c | d | e | f; exact hND a; exact hNM b; exact hNHL c; exact hNHS d; exact hNLL e; exact hNLS f
      ((((((((((((((((((((hM37 x hx hNR).trans (hM35 x hx hNR)).trans (hM34 x hx hNR)).trans (hM33 x hx hNR)).trans (hM32 x hx hNR)).trans (hM31 x hx hNR)).trans (hM30 x hx hNR)).trans (hM29 x hx hNR)).trans (hM28 x hx hNR)).trans (hM27 x hx hNR)).trans (hM26 x hx hNR)).trans (hM25 x hx hNR)).trans (hM24 x hx hNR)).trans (hM23 x hx hNR)).trans (hM22 x hx hNR)).trans (hM21 x hx hNR)).trans (hM20 x hx hNR)).trans (hM17 x hx hNR)).trans (hM16 x hx hNR)).trans ((hM10 x hx hNR).trans ((hM9 x hx hNR).trans ((hM5 x hx hNR).trans ((hM4 x hx hNR).trans (hMC x hx id))))))⟩

private theorem op17_pfl_leg_frame {input : Ptr} {s s' : SvmState}
    (hSpLo : 64 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleClaimResolved input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s mkt ∧ UserSecurity.AccInTx n dex s pfl ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      slotIdx.toNat < MAX_LEGS.toNat ∧
      LeanSVM.Verify.readPubkey s (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx + LegOff.market) =
        LeanSVM.Verify.readPubkey s (AccountView.keyPtr mkt) ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
        ¬ inPflHdr4 (AccountView.dataPtr pfl) x →
        ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x →
        s'.mem x = s.mem x) := by
  unfold Program.handleClaimResolved at hCall
  obtain ⟨⟨dex, mkt, pfl, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨ndDex, ndMkt, ndPfl⟩ := parseStrict3_nonDup h0
  obtain ⟨n, hP0, _, _, hRDex, hRMkt, hRPfl⟩ := UserSecurity.parseStrict3_reach h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _, hMktLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _, hPflLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h10; subst s10
  obtain ⟨mid, s11, h11, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h11; subst s11
  obtain ⟨slotIdx, s12, h12, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim h13; subst s13
  have hSlLt : slotIdx.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, hMkEq⟩ := ChainOpSplSwaps.requireKeyEq_ok h14; subst s14
  have ⟨hDexLo, hDexHi⟩ := (hWf n dex ix progId hP0).1 dex hRDex ndDex
  have ⟨hMktLo, hMktHi⟩ := (hWf n dex ix progId hP0).1 mkt hRMkt ndMkt
  have ⟨hPflLo, hPflHi⟩ := (hWf n dex ix progId hP0).1 pfl hRPfl ndPfl
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hDexLen; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hMktLen; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; have := congrArg UInt64.toNat hPflLen; omega
  have hHNW : (AccountView.dataPtr pfl).toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
  have hLNW := legPtrAt_nw hPNW hSlLt
  let R : UInt64 → Prop := fun x =>
    inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨
    inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x ∨
    inPflHdr4 (AccountView.dataPtr pfl) x ∨
    inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x
  have hD : ∀ x, inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x → R x := fun _ hx => Or.inl hx
  have hM : ∀ x, inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x → R x := fun _ hx => Or.inr (Or.inl hx)
  have hH : ∀ x, inPflHdr4 (AccountView.dataPtr pfl) x → R x := fun _ hx => Or.inr (Or.inr (Or.inl hx))
  have hL : ∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat x → R x := fun _ hx => Or.inr (Or.inr (Or.inr hx))
  have hSweep : CpiFreeSpec R 0 (Program.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)) := by
    unfold Program.sweepResolvedDust
    refine cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_ite (fun _ => ?_) (fun _ => cfs_pure ())
    have hRes : CpiFreeSpec R 0 (do
        if (← loadU8 (AccountView.dataPtr mkt) MktOff.status) == STATUS_RESOLVED then do
          storeU64 (AccountView.dataPtr mkt) MktOff.insFronted 0
          if (← loadU64 (AccountView.dataPtr mkt) MktOff.totalInsShares) == 0 then do
            let oi ← loadU64 (AccountView.dataPtr mkt) MktOff.insurance
            if oi > 0 then do storeU64 (AccountView.dataPtr mkt) MktOff.insurance 0; Program.subU64At (AccountView.dataPtr dex) DexOff.totalInsurance oi; Program.addU64At (AccountView.dataPtr dex) DexOff.totalSurplus oi) :=
      cfs_bind0 (cfs_loadU8 _ _) fun _ => cfs_ite
        (fun _ => cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
          cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_ite
            (fun _ => cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_ite
              (fun _ => cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
                cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD) fun _ =>
                cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD) fun _ => cfs_pure ()) fun _ => cfs_pure ()) fun _ => cfs_pure ()
    exact cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_have <| cfs_ite
      (fun _ => cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
        cfs_bind0 (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD) fun _ =>
        cfs_bind0 (cfs_loadU64 _ _) fun _ => cfs_have <| cfs_ite
          (fun _ => cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
            cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD) fun _ => hRes)
          (fun _ => cfs_bind0 (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD) fun _ => hRes))
      fun _ => hRes
  obtain ⟨_, b1, hb1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure hb1; subst b1
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb2; subst b2
  obtain ⟨_, b3, hb3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim hb3; subst b3
  obtain ⟨posPnl, b4, hb4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb4; subst b4
  obtain ⟨resNum, b5, hb5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb5; subst b5
  obtain ⟨resDen, b6, hb6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hb6; subst b6
  have hAfterPnl : ∀ (st : SvmState), st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.posPnl 0
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        Program.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)) st = .ok () s' →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = st.mem x := fun st hSpSt hK =>
    ((cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNW) (by decide) hL) fun _ =>
      cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hPNW hSlLt hH hL) fun _ => hSweep).2 st () s' (Nat.zero_le _) hSpSt hK).2.2.2.2
  have hAfterPay0 : ∀ (st : SvmState), st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        if posPnl > 0 then Program.subU64At (AccountView.dataPtr mkt) MktOff.totalPosPnl posPnl
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.posPnl 0
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        Program.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)) st = .ok () s' →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = st.mem x := fun st hSpSt hK => by
    by_cases hp : posPnl > 0
    · simp only [hp, ↓reduceIte] at hK
      obtain ⟨_, c2, hc2, hK⟩ := bind_ok_elim hK
      have ⟨_, _, hLe2, _, hM2⟩ := (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM).2 st () c2 (Nat.zero_le _) hSpSt hc2
      exact fun x hx hNR => (hAfterPnl c2 (by omega) hK x hx hNR).trans (hM2 x hx hNR)
    · simp only [hp, ↓reduceIte] at hK
      exact hAfterPnl st hSpSt hK
  have hAfterPay : ∀ (pay : UInt64) (st : SvmState), st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      (do
        if pay > 0 then do Program.subU64At (AccountView.dataPtr mkt) MktOff.realizedPool pay; Program.subU64At (AccountView.dataPtr dex) DexOff.totalResidual pay; Program.addU64At (AccountView.dataPtr pfl) PflOff.capital pay; Program.addU64At (AccountView.dataPtr dex) DexOff.totalCapital pay
        if posPnl > 0 then Program.subU64At (AccountView.dataPtr mkt) MktOff.totalPosPnl posPnl
        storeU64 (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) LegOff.posPnl 0
        Program.freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        Program.sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt)) st = .ok () s' →
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = st.mem x := fun pay st hSpSt hK => by
    by_cases hp : pay > 0
    · simp only [hp, ↓reduceIte] at hK
      obtain ⟨_, c1a, hc1a, hK⟩ := bind_ok_elim hK
      have ⟨_, _, hLe1a, _, hM1a⟩ := (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM).2 st () c1a (Nat.zero_le _) hSpSt hc1a
      obtain ⟨_, c1b, hc1b, hK⟩ := bind_ok_elim hK
      have ⟨_, _, hLe1b, _, hM1b⟩ := (cfs_subU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD).2 c1a () c1b (Nat.zero_le _) (by omega) hc1b
      obtain ⟨_, c1c, hc1c, hK⟩ := bind_ok_elim hK
      have ⟨_, _, hLe1c, _, hM1c⟩ := (cfs_addU64At_hdr4 hHNW (by decide) hH).2 c1b () c1c (Nat.zero_le _) (by omega) hc1c
      obtain ⟨_, c1d, hc1d, hK⟩ := bind_ok_elim hK
      have ⟨_, _, hLe1d, _, hM1d⟩ := (cfs_addU64At_in (sz := DexOff.size.toNat) hDNW (by decide) hD).2 c1c () c1d (Nat.zero_le _) (by omega) hc1d
      exact fun x hx hNR => ((((hAfterPay0 c1d (by omega) hK x hx hNR).trans (hM1d x hx hNR)).trans (hM1c x hx hNR)).trans (hM1b x hx hNR)).trans (hM1a x hx hNR)
    · simp only [hp, ↓reduceIte] at hK
      exact hAfterPay0 st hSpSt hK
  have hM2 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R x → s'.mem x = s.mem x := by
    by_cases hZ : (resDen == 0 || posPnl == 0) = true
    · simp only [hZ, ↓reduceIte] at k
      obtain ⟨pay, b7, hb7, k⟩ := bind_ok_elim k; cases hb7
      exact hAfterPay 0 s hSpHi k
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at k
      obtain ⟨pay, b7, hb7, k⟩ := bind_ok_elim k
      have ⟨_, _, hLe7, _, hM7⟩ := (cfs_mulDiv64 (R := R) _ _ _).2 s pay b7 (by omega) hSpHi hb7
      exact fun x hx hNR => (hAfterPay pay b7 (by omega) k x hx hNR).trans (hM7 x hx hNR)
  exact ⟨n, dex, mkt, pfl, ix, progId, slotIdx, hP0, hRDex, hRMkt, hRPfl, ndDex, ndMkt, ndPfl,
    hDexLen, hMktLen, hPflLen, hSlLt, hMkEq.symm, fun x hx hND hNM hNH hNL =>
    hM2 x hx (fun hr => by rcases hr with a | b | c | d; exact hND a; exact hNM b; exact hNH c; exact hNL d)⟩

/-! ===========================================================================
    SECTION 6: P1 TRACE-LEVEL RUG ISOLATION (`OtherMarketBoundedTrace`, ALL 24 OPCODES + OP 23)
    =========================================================================== -/

/-- Protected portfolio addresses for P1: `owner` (40..71), `dataLen` (80..87), `magic` (0..3),
    and the entire 104-byte `leg[slotB]` slice. -/
private def InPflProt (p : AccountView) (slotB : Nat) (x : UInt64) : Prop :=
  inSpanNat (p + 40) 32 x ∨
  inSpanNat (p + 80) 8 x ∨
  inSpanNat (AccountView.dataPtr p) 4 x ∨
  inSpanNat (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB)) PflOff.legStride.toNat x

/-- Single-tx P1 slot preservation for live portfolio `pKey` with active leg `slotB` on `mktB`:
    either every byte in `InPflProt` is unchanged, OR the slot was permanently closed (`MAGIC_CLOSED`). -/
private def PflLegOrClosePres (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId pKey : Pubkey) (slotB : Nat) (sPost : SvmState) : Prop :=
  ∀ (j : Nat) (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
    (metas[j]'hj).key = pKey →
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∧
    ((∀ x, (inSpanNat (AccountView.dataPtr p) 4 x ∨
            inSpanNat (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB)) PflOff.legStride.toNat x) →
          sPost.mem x = (serializeTx c metas signers ix progId).mem x) ∨
     sPost.readU32 (AccountView.dataPtr p) = MAGIC_CLOSED)

private theorem pflLegOrClosePres_of_prot
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey : Pubkey} {slotB : Nat} {sPost : SvmState}
    (h : ∀ (j : Nat) (hj : j < metas.length)
      (_hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey →
      ∀ x, InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB x →
        sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    PflLegOrClosePres c metas signers ix progId pKey slotB sPost :=
  fun j hj hnd hkj =>
    ⟨fun x hx => h j hj hnd hkj x (Or.inl hx),
     fun x hx => h j hj hnd hkj x (Or.inr (Or.inl hx)),
     Or.inl fun x hx => h j hj hnd hkj x (hx.elim (fun h1 => Or.inr (Or.inr (Or.inl h1))) (fun h2 => Or.inr (Or.inr (Or.inr h2))))⟩

/-- Helper: in `serializeTx`, if `pKey` has `ChainPflActive` with active leg `slotB` on `mktB`,
    then at non-dup slot `j` for `pKey`, `leg[slotB].active ≠ 0` and `leg[slotB].market = mktB`. -/
private theorem serializeTx_pfl_leg_active_mkt
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat}
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hkj : (metas[j]'hj).key = pKey) :
    let sPre := serializeTx c metas signers ix progId
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    let slU := UInt64.ofNat slotB
    sPre.readU8 (Program.legPtrAt (AccountView.dataPtr p) slU + LegOff.active) ≠ 0 ∧
    LeanSVM.Verify.readPubkey sPre (Program.legPtrAt (AccountView.dataPtr p) slU + LegOff.market) = mktB := by
  have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
  have hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by rw [hOr]; exact hAct.2.1
  have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hI.2.1; omega)
  have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by
    rw [hDN, ← hSz]; have := hI.2.1; omega
  have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hLpN := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
  rw [hSlU] at hLpN
  have hFitA : legByteOff slotB + LegOff.active.toNat < (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hSz]; unfold legByteOff; rw [show PflOff.legStride.toNat = 104 from rfl]
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl
    have : LegOff.active.toNat = 0 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  have hFitM : legByteOff slotB + LegOff.market.toNat + 32 ≤ (c.acctOrEmpty (metas[j]'hj).key).data.size := by
    rw [hSz]; unfold legByteOff; rw [show PflOff.legStride.toNat = 104 from rfl]
    have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl
    have : LegOff.market.toNat = 16 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
  have hByteA := hI.2.2.2.2.2.2.2.2.2 (legByteOff slotB + LegOff.active.toNat) hFitA
  have hAddrA : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.active =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (legByteOff slotB + LegOff.active.toNat) := by
    apply UInt64.toNat_inj.mp
    have hSzEq : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := hSz
    have h0N : (0 : UInt64).toNat = 0 := rfl
    rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0, hLpN, u64_add_ofNat_toNat_noWrap (by rw [hSzEq] at hFitA; omega)]
    omega
  have hAddrM : Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.market =
      AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat (legByteOff slotB + LegOff.market.toNat) := by
    apply UInt64.toNat_inj.mp
    have hO := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) (b := LegOff.market)
      (by rw [hLpN]; unfold legByteOff; rw [show PflOff.legStride.toNat = 104 from rfl]; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : LegOff.market.toNat = 16 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
    rw [hO, hLpN, u64_add_ofNat_toNat_noWrap (by rw [hSz] at hFitM; omega)]; omega
  refine ⟨?_, ?_⟩
  · change (serializeTx c metas signers ix progId).mem _ ≠ 0
    rw [hAddrA, hByteA, hOr]; exact hLegAct
  · rw [hAddrM]
    have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj hnd (legByteOff slotB + LegOff.market.toNat) hFitM
    rw [hOr] at hPk; exact hPk.trans hLegMkt

/-- Helper: keyPtr of non-dup slot `jm` is in `[ACC_MEM_LO, 2^64-32)` and disjoint from data of
    any non-dup slots `jd`, `jm`, `jp1`, `jp2`. -/
private theorem slot_keyPtr_disj_layout2
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {jd jm jp1 jp2 : Nat}
    (hjd : jd < metas.length) (hjm : jm < metas.length) (hjp1 : jp1 < metas.length) (hjp2 : jp2 < metas.length)
    (hdm : jd ≠ jm) (hmp1 : jm ≠ jp1) (hmp2 : jm ≠ jp2)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false)
    (hndP1 : ((txAccSpecs c metas signers)[jp1]'(by rw [txAccSpecs_length]; exact hjp1)).isDup = false)
    (hndP2 : ((txAccSpecs c metas signers)[jp2]'(by rw [txAccSpecs_length]; exact hjp2)).isDup = false)
    (hSzD : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hSzM : (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hSzP1 : (c.acctOrEmpty (metas[jp1]'hjp1).key).data.size = PflOff.size.toNat)
    (hSzP2 : (c.acctOrEmpty (metas[jp2]'hjp2).key).data.size = PflOff.size.toNat) :
    let pm := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm
    ACC_MEM_LO.toNat ≤ (AccountView.keyPtr pm).toNat ∧ (AccountView.keyPtr pm).toNat + 32 < 2 ^ 64 ∧
    (∀ x, inSpanNat (AccountView.keyPtr pm) 32 x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x ∧
      ¬ inSpanNat (AccountView.dataPtr pm) MktOff.size.toNat x ∧
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp1)) PflOff.size.toNat x ∧
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp2)) PflOff.size.toNat x) := by
  have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
  have hK := ChainOpSplSwaps.keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by have := hIm.2.1; omega)
  have hDm := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by have := hIm.2.1; omega)
  refine ⟨by rw [hK]; have := hIm.1; omega, by rw [hK]; have := hIm.2.1; omega, fun x hx => ?_⟩
  have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (88 + (c.acctOrEmpty (metas[jm]'hjm).key).data.size) x := by
    unfold inSpanNat at hx ⊢; rw [hK] at hx; omega
  exact ⟨not_in_other_slot_data (progId := progId) hB hjm hjd hdm.symm hndM hndD hxIn (by rw [hSzD]; omega),
    fun hm => by unfold inSpanNat at hx hm; rw [hK] at hx; rw [hDm] at hm; omega,
    not_in_other_slot_data (progId := progId) hB hjm hjp1 hmp1 hndM hndP1 hxIn (by rw [hSzP1]; omega),
    not_in_other_slot_data (progId := progId) hB hjm hjp2 hmp2 hndM hndP2 hxIn (by rw [hSzP2]; omega)⟩

/-- Outside-account frame for compiled `Program.tradeCore` (ZERO `hActB`/`hMkNe`/`rewardBps` assumptions!):
    every byte `≥ ACC_MEM_LO` outside `{dData, mData, fLData, fSData}` is preserved, and stack above `s.stackSp` is preserved. -/
theorem tradeCore_frame_outside
    {dData mData fLData fSData argsPtr : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fLData fSData)
    (hSpLo : 1024 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.tradeCore dData mData fLData fSData argsPtr s = .ok () s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fLData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 1024 ∧
    (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := by
  have ⟨hSpLe, hSpDr, hStk⟩ := ss_tradeCore (lo := s.stackSp.toNat) hL s () s' hSpLo (Nat.le_refl _) hSpHi hCall
  refine ⟨?_, hSpLe, hSpDr, hStk⟩
  let ROut : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨
    inSpanNat fLData PflOff.size.toNat x ∨ inSpanNat fSData PflOff.size.toNat x
  have hSubR : ∀ {sl1 sl2 : UInt64}, sl1.toNat < MAX_LEGS.toNat → sl2.toNat < MAX_LEGS.toNat →
      ∀ x, RTrade dData mData fLData fSData sl1 sl2 x → ROut x := fun {sl1 sl2} hs1 hs2 x hr => by
    rcases hr with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by unfold inPflHdr4 at h; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
    · exact Or.inr (Or.inr (Or.inr (by unfold inPflHdr4 at h; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)))
    · have hN := legPtrAt_toNat hL.l1.pHi hs1; unfold inSpanNat at h; rw [hN] at h; unfold legByteOff at h
      rw [show PflOff.legStride.toNat = 104 from rfl] at h
      exact Or.inr (Or.inr (Or.inl (by unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)))
    · have hN := legPtrAt_toNat hL.l2.pHi hs2; unfold inSpanNat at h; rw [hN] at h; unfold legByteOff at h
      rw [show PflOff.legStride.toNat = 104 from rfl] at h
      exact Or.inr (Or.inr (Or.inr (by unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)))
  have hFindIn : ∀ {fData : Ptr} (hNW : fData.toNat + PflOff.size.toNat < 2 ^ 64)
      (hIn : ∀ x, inSpanNat fData PflOff.size.toNat x → ROut x)
      {mk mid sl : UInt64} {st st' : SvmState}, st.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.findOrAllocLegSlot fData mk mid st = .ok sl st' →
      sl.toNat < MAX_LEGS.toNat ∧ st'.stackSp = st.stackSp ∧
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ROut x → st'.mem x = st.mem x := fun {fData} hNW hIn {mk mid sl st st'} hHi hF => by
    have hLt := ChainOpSplSwaps.findOrAllocLegSlot_lt_max hF
    have ⟨_, _, h1, h2, h3⟩ := (cfs_findOrAllocLegSlot_in hNW hIn).2 st sl st' (Nat.zero_le _) hHi hF
    exact ⟨hLt, UInt64.toNat_inj.mp (by omega), h3⟩
  unfold Program.tradeCore at hCall
  obtain ⟨mktKeyPtr, s1, h1, k⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  obtain ⟨mode, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨allowWide, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h3; subst s3
  obtain ⟨qty, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  obtain ⟨execPrice, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  obtain ⟨freshCtx, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h7; subst s7
  obtain ⟨st, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h8; subst s8
  obtain ⟨curSlot, sClk, hClk, k⟩ := bind_ok_elim k
  have ⟨_, _, hLeC, hDrC, hMC⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot sClk (by omega) hSpHi hClk
  obtain ⟨mid, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h9; subst s9
  have hCheckOrEq : ∀ a2, Program.checkOracleFresh mData curSlot sClk = .ok () a2 → a2 = sClk := fun a2 h => by
    unfold Program.checkOracleFresh at h
    obtain ⟨_, t1, ht1, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure ht1).2] at h
    obtain ⟨_, t2, ht2, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure ht2).2] at h
    exact (UserSecurity.require_ok_elim h).2
  have hFinal : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ROut x → s'.mem x = sClk.mem x := by
    by_cases hm0 : (mode == 0) = true
    · simp only [hm0, ↓reduceIte] at k
      obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
      obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha2; subst a2
      obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha3; subst a3
      obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k
      have ha4Eq : a4 = sClk := hCheckOrEq a4 ha4
      subst a4
      obtain ⟨slotL, a5, ha5, k⟩ := bind_ok_elim k
      have ⟨hSL, hSp5, hM5⟩ := hFindIn hL.l1.pHi (fun _ h => Or.inr (Or.inr (Or.inl h))) (by omega) ha5
      obtain ⟨slotS, a6, ha6, k⟩ := bind_ok_elim k
      have ⟨hSS, hSp6, hM6⟩ := hFindIn hL.l2.pHi (fun _ h => Or.inr (Or.inr (Or.inr h))) (by rw [hSp5]; omega) ha6
      have ⟨_, _, _, _, hM7⟩ := (cfs_tradeCore_mode0 hL hSL hSS).2 a6 () s' (by rw [hSp6, hSp5]; omega) (by rw [hSp6, hSp5]; omega) k
      exact fun x hx hNR => ((hM7 x hx (fun hr => hNR (hSubR hSL hSS x hr))).trans (hM6 x hx hNR)).trans (hM5 x hx hNR)
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at k
      by_cases hm1 : (mode == 1) = true
      · simp only [hm1, ↓reduceIte] at k
        obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
        obtain ⟨slotL, a2, ha2, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha2; subst a2
        obtain ⟨slotS, a3, ha3, k⟩ := bind_ok_elim k; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha3; subst a3
        obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; have ⟨hSLB, _⟩ := UserSecurity.require_ok_elim ha4; subst a4
        rcases Bool.and_eq_true _ _ |>.mp hSLB with ⟨hLB, hSB⟩
        have hSL : slotL.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hLB)
        have hSS : slotS.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSB)
        obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha5; subst a5
        obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha6; subst a6
        have ⟨_, _, _, _, hM7⟩ := (cfs_tradeCore_mode1 hL hSL hSS).2 sClk () s' (by omega) (by omega) k
        exact fun x hx hNR => hM7 x hx (fun hr => hNR (hSubR hSL hSS x hr))
      · simp only [hm1, Bool.false_eq_true, ↓reduceIte] at k
        by_cases hm23 : (mode == 2 || mode == 3) = true
        · simp only [hm23, ↓reduceIte] at k
          obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha1; subst a1
          have hM23Body : ∀ sF : SvmState, sF = sClk → (do
              let oiSide ← loadU64 mData (if mode == 2 then MktOff.oiLong else MktOff.oiShort)
              let rMktSide ← loadU64 mData (if mode == 2 then MktOff.rawBasisLong else MktOff.rawBasisShort)
              SolanaM.require (oiSide > 0 && qty <= oiSide) PErr.invalidParams
              let slotSell ← Program.findLegLoop fLData mid 0
              SolanaM.require (slotSell < MAX_LEGS) PErr.legNotFound
              let lpSell := Program.legPtrAt fLData slotSell
              Program.requireKeyEq mktKeyPtr (lpSell + LegOff.market) PErr.marketMismatch
              SolanaM.require ((← loadU8 lpSell LegOff.side) == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
              let slotBuy ← Program.findOrAllocLegSlot fSData mktKeyPtr mid
              let lpBuy := Program.legPtrAt fSData slotBuy
              let sBuy ← loadU8 lpBuy LegOff.side
              SolanaM.require (sBuy == SIDE_FLAT || sBuy == if mode == 2 then SIDE_LONG else SIDE_SHORT) PErr.invalidSide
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
                let cBuy ← loadU64 fSData PflOff.capital; SolanaM.require (cBuy >= fee) PErr.insufficientFunds
                storeU64 fSData PflOff.capital (cBuy - fee); Program.creditTradeFee dData mData fee
                Program.updatePremiumEwma mData qty execPrice markP oiSide fee
              if sBuy == SIDE_FLAT then do
                storeU8 lpBuy LegOff.side (if mode == 2 then SIDE_LONG else SIDE_SHORT)
                storeU64 lpBuy LegOff.entryK (← loadU64 mData (if mode == 2 then MktOff.kLong else MktOff.kShort))
                Program.addU64At mData MktOff.activeLegs 1
              Program.addU64At lpBuy LegOff.rawBasis rawXfer
              Program.syncLegMargins mData fSData slotBuy curSlot
              Program.requirePortfolioIm fSData freshCtx curSlot
              if execPrice != 0 && execPrice != markP then
                let sellerPaid := (mode == 2 && execPrice < markP) || (mode == 3 && execPrice > markP)
                if sellerPaid then Program.requirePortfolioIm fLData freshCtx curSlot
              Program.freeLegIfEmpty fLData slotSell
              log64 EvtTag.trade ((mid <<< 8) ||| mode.toUInt64) qty execPrice (← loadU64 mData MktOff.markPrice)) sF = .ok () s' →
              ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ ROut x → s'.mem x = sClk.mem x := fun sF hsF k1 => by
            subst hsF
            obtain ⟨oiS, a3, ha3, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha3; subst a3
            obtain ⟨rMS, a4, ha4, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha4; subst a4
            obtain ⟨_, a5, ha5, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha5; subst a5
            obtain ⟨slotSell, a6, ha6, k1⟩ := bind_ok_elim k1; have _ := UserSecurity.findLegLoop_ok_pure _ _ _ ha6; subst a6
            obtain ⟨_, a7, ha7, k1⟩ := bind_ok_elim k1; have ⟨hSlB, _⟩ := UserSecurity.require_ok_elim ha7; subst a7
            have hSL : slotSell.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hSlB)
            obtain ⟨_, a8, ha8, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure ha8; subst a8
            obtain ⟨_, a9, ha9, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure ha9; subst a9
            obtain ⟨_, a10, ha10, k1⟩ := bind_ok_elim k1; have ⟨_, _⟩ := UserSecurity.require_ok_elim ha10; subst a10
            obtain ⟨slotBuy, a11, ha11, k1⟩ := bind_ok_elim k1
            have ⟨hSB, hSp11, hM11⟩ := hFindIn hL.l2.pHi (fun _ h => Or.inr (Or.inr (Or.inr h))) (by omega) ha11
            have ⟨_, _, _, _, hM12⟩ := (cfs_tradeCore_mode23 hL hSL hSB).2 a11 () s' (by rw [hSp11]; omega) (by rw [hSp11]; omega) k1
            exact fun x hx hNR => (hM12 x hx (fun hr => hNR (hSubR hSL hSB x hr))).trans (hM11 x hx hNR)
          by_cases hStA : (st == STATUS_ACTIVE) = true
          · simp only [hStA, ↓reduceIte] at k
            obtain ⟨_, a2, ha2, k1⟩ := bind_ok_elim k; exact hM23Body a2 (hCheckOrEq a2 ha2) k1
          · simp only [hStA, Bool.false_eq_true, ↓reduceIte] at k; exact hM23Body sClk rfl k
        · simp only [hm23, Bool.false_eq_true, ↓reduceIte] at k; unfold SolanaM.fail at k; cases k
  exact fun x hx hD hM hL1 hL2 => (hFinal x hx (fun hr => by rcases hr with a | b | c | d; exact hD a; exact hM b; exact hL1 c; exact hL2 d)).trans (hMC x hx id)

/-- Outside-account frame for compiled `Program.tradeNettedCore` (ZERO `hActB`/`hMkNe`/`rewardBps` assumptions!). -/
theorem tradeNettedCore_frame_outside
    {dData mData fBData fSData argsPtr : Ptr} {s s' : SvmState}
    (hL : UserSecurity.ValidLayout2 dData mData fBData fSData)
    (hSpLo : 3200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCall : Program.tradeNettedCore dData mData fBData fSData argsPtr s = .ok () s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
    s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
    (∀ x : UInt64, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := by
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Program.tradeNettedCore at hCall
  obtain ⟨mktKeyPtr, s1, h1, k⟩ := bind_ok_elim hCall; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h1; subst s1
  obtain ⟨awc, s2, h2, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  obtain ⟨qty, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h3; subst s3
  obtain ⟨execP, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h4; subst s4
  obtain ⟨fCtx, s5, h5, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h5; subst s5
  obtain ⟨_, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h6; subst s6
  obtain ⟨mid, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h7; subst s7
  obtain ⟨cB, s8, h8, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe8, hDr8, hM8⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fBData mid SIDE_SHORT).2 s cB s8 (by omega) hSpHi h8
  have ⟨_, _, hS8⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fBData mid SIDE_SHORT s cB s8 (by omega) (Nat.le_refl _) hSpHi h8
  obtain ⟨cS, s9, h9, k⟩ := bind_ok_elim k
  have ⟨_, _, hLe9, hDr9, hM9⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fSData mid SIDE_LONG).2 s8 cS s9 (by omega) (by omega) h9
  have ⟨_, _, hS9⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fSData mid SIDE_LONG s8 cS s9 (by omega) (by omega) hSpHi h9
  obtain ⟨subArgs, s10, h10, k⟩ := bind_ok_elim k
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hS10 : subArgs = s10.stackSp ∧ s10.stackSp.toNat = s9.stackSp.toNat - 40 ∧ s10.mem = s9.mem := by
    unfold stackAlloc rawStackAlloc at h10; dsimp only at h10; cases h10
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl40]; omega), hAl40], rfl⟩
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have hs11 := UserSecurity.storeU64_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have hs12 := UserSecurity.storeU64_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have hs13 := UserSecurity.storeU64_ok_pure h13
  have hSubNat : subArgs.toNat = s9.stackSp.toNat - 40 := by rw [hS10.1, hS10.2.1]
  have hSubSp13 : s13.stackSp = subArgs := by rw [hs13]; exact hS10.1.symm
  have hWrSub : ∀ (st : SvmState) (off v : UInt64), off.toNat ≤ 32 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (st.writeU64 (subArgs + off) v).mem x = st.mem x) ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → (st.writeU64 (subArgs + off) v).mem x = st.mem x) := fun st off v ho => by
    have ha := u64_add_nw (a := subArgs) (b := off) (by omega)
    exact ⟨fun x hx => UserSecurity.mem_writeU64_outside_pure st _ x v (by omega) (fun hin => by omega),
           fun x hx => UserSecurity.mem_writeU64_outside_pure st _ x v (by omega) (fun hin => by omega)⟩
  have hWrSub8 : ∀ (st : SvmState) (off : UInt64) (v : UInt8), off.toNat ≤ 32 →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (st.writeU8 (subArgs + off) v).mem x = st.mem x) ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → (st.writeU8 (subArgs + off) v).mem x = st.mem x) := fun st off v ho => by
    have ha := u64_add_nw (a := subArgs) (b := off) (by omega)
    exact ⟨fun x hx => mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hin; rw [ha] at hin; have : (1 : UInt64).toNat = 1 := rfl; omega),
           fun x hx => mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hin; rw [ha] at hin; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩
  let Good (st : SvmState) (drop : Nat) : Prop :=
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
      ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → st.mem x = s.mem x) ∧
    st.stackSp.toNat ≤ subArgs.toNat ∧ s.stackSp.toNat ≤ st.stackSp.toNat + drop ∧
    (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → st.mem x = s.mem x)
  have hGood13 : Good s13 56 := by
    have hAcc13 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s13.mem x = s.mem x := fun x hx => by
      rw [hs13, (hWrSub _ 32 fCtx (by decide)).1 x hx, (hWrSub _ 24 execP (by decide)).1 x hx, (hWrSub _ 0 _ (by decide)).1 x hx, hS10.2.2, hM9 x hx id, hM8 x hx id]
    exact ⟨fun x hx _ _ _ _ => hAcc13 x hx, by rw [hSubSp13]; exact Nat.le_refl _, by rw [hSubSp13]; omega,
      fun x hx1 hx2 => by rw [hs13, (hWrSub _ 32 fCtx (by decide)).2 x hx1, (hWrSub _ 24 execP (by decide)).2 x hx1, (hWrSub _ 0 _ (by decide)).2 x hx1, hS10.2.2, hS9 x hx1 hx2, hS8 x hx1 hx2]⟩
  have hLSw : UserSecurity.ValidLayout2 dData mData fSData fBData :=
    { l1 := hL.l2, l2 := hL.l1, p12 := hL.p12.symm }
  have hStepTc : ∀ (sw : Bool) {st st' : SvmState} {drop : Nat}, drop + 1024 ≤ 3200 → Good st drop →
      Program.tradeCore dData mData (if sw then fSData else fBData) (if sw then fBData else fSData) subArgs st = .ok () st' →
      Good st' (drop + 1024) := fun sw {st st' drop} hD hG hTc => by
    cases sw
    · simp only [Bool.false_eq_true, ↓reduceIte] at hTc
      have ⟨hM, hLe, hDr, hStk⟩ := tradeCore_frame_outside hL (by have := hG.2.2.1; omega) (by have := hG.2.1; omega) hTc
      exact ⟨fun x hx hd hm hb hs => (hM x hx hd hm hb hs).trans (hG.1 x hx hd hm hb hs),
        Nat.le_trans hLe hG.2.1, by have := hG.2.2.1; omega,
        fun x hx1 hx2 => (hStk x (by have := hG.2.1; omega) hx2).trans (hG.2.2.2 x hx1 hx2)⟩
    · simp only [↓reduceIte] at hTc
      have ⟨hM, hLe, hDr, hStk⟩ := tradeCore_frame_outside hLSw (by have := hG.2.2.1; omega) (by have := hG.2.1; omega) hTc
      exact ⟨fun x hx hd hm hb hs => (hM x hx hd hm hs hb).trans (hG.1 x hx hd hm hb hs),
        Nat.le_trans hLe hG.2.1, by have := hG.2.2.1; omega,
        fun x hx1 hx2 => (hStk x (by have := hG.2.1; omega) hx2).trans (hG.2.2.2 x hx1 hx2)⟩
  have hStep3 : ∀ (b0 : SvmState) (rem2 : UInt64), Good b0 2120 →
      (if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fBData fSData subArgs else pure ()) b0 = .ok () s' →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := fun b0 rem2 hG h3 => by
    by_cases hr2 : rem2 > 0
    · simp only [hr2, ↓reduceIte] at h3
      obtain ⟨_, c1, hc1, h3⟩ := bind_ok_elim h3; have hsc1 := UserSecurity.storeU64_ok_pure hc1; subst c1
      obtain ⟨_, c2, hc2, h3⟩ := bind_ok_elim h3; have hsc2 := UserSecurity.storeU64_ok_pure hc2
      have hGc2 : Good c2 2120 := by
        rw [hsc2]; exact ⟨fun x hx hd hm hb hs => ((hWrSub _ 16 rem2 (by decide)).1 x hx).trans (((hWrSub _ 8 0 (by decide)).1 x hx).trans (hG.1 x hx hd hm hb hs)),
          hG.2.1, hG.2.2.1, fun x hx1 hx2 => ((hWrSub _ 16 rem2 (by decide)).2 x hx1).trans (((hWrSub _ 8 0 (by decide)).2 x hx1).trans (hG.2.2.2 x hx1 hx2))⟩
      have hGf := hStepTc false (by omega) hGc2 h3
      exact ⟨hGf.1, by have := hGf.2.1; omega, by have := hGf.2.2.1; omega, hGf.2.2.2⟩
    · simp only [hr2, ↓reduceIte] at h3; cases h3
      exact ⟨hG.1, by have := hG.2.1; omega, by have := hG.2.2.1; omega, hG.2.2.2⟩
  have hStep2 : ∀ (b0 : SvmState), Good b0 1080 →
      (do
       let rem1 := qty - (if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS))
       let mut rem2 := rem1
       if rem1 > 0 then do
         let remS ← Program.legCloseCapU64 mData fSData mid SIDE_LONG
         let remB ← Program.legCloseCapU64 mData fBData mid SIDE_SHORT
         if remS > 0 then do
           let xfer := if rem1 < remS then rem1 else remS
           storeU64 subArgs 8 2; storeU64 subArgs 16 xfer; Program.tradeCore dData mData fSData fBData subArgs
           rem2 := rem1 - xfer
         else if remB > 0 then do
           let xfer := if rem1 < remB then rem1 else remB
           storeU64 subArgs 8 3; storeU64 subArgs 16 xfer; Program.tradeCore dData mData fBData fSData subArgs
           rem2 := rem1 - xfer
       if rem2 > 0 then do storeU64 subArgs 8 0; storeU64 subArgs 16 rem2; Program.tradeCore dData mData fBData fSData subArgs else pure ()) b0 = .ok () s' →
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat mData MktOff.size.toNat x →
        ¬ inSpanNat fBData PflOff.size.toNat x → ¬ inSpanNat fSData PflOff.size.toNat x → s'.mem x = s.mem x) ∧
      s'.stackSp.toNat ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ s'.stackSp.toNat + 3200 ∧
      (∀ x, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → s'.mem x = s.mem x) := fun b0 hG0 h2 => by
    let rem1 := qty - (if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS))
    by_cases hr1 : rem1 > 0
    · simp only [rem1] at hr1; simp only [hr1, ↓reduceIte] at h2
      obtain ⟨remS, b1, hb1, h2⟩ := bind_ok_elim h2
      have ⟨_, _, hLe1, hDr1, hM1⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fSData mid SIDE_LONG).2 b0 remS b1 (by have := hG0.2.2.1; omega) (by have := hG0.2.1; omega) hb1
      have ⟨_, _, hS1⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fSData mid SIDE_LONG b0 remS b1 (by have := hG0.2.2.1; omega) (by have := hG0.2.1; omega) (by have := hG0.2.1; omega) hb1
      obtain ⟨remB, b2, hb2, h2⟩ := bind_ok_elim h2
      have ⟨_, _, hLe2, hDr2, hM2⟩ := (cfs_legCloseCapU64 (R := fun _ => False) mData fBData mid SIDE_SHORT).2 b1 remB b2 (by have := hG0.2.2.1; omega) (by have := hG0.2.1; omega) hb2
      have ⟨_, _, hS2⟩ := ss_legCloseCapU64 (lo := s.stackSp.toNat) mData fBData mid SIDE_SHORT b1 remB b2 (by have := hG0.2.2.1; omega) (by have := hG0.2.1; omega) (by have := hG0.2.1; omega) hb2
      have hGb2 : Good b2 1096 := ⟨fun x hx hd hm hb hs => (hM2 x hx id).trans ((hM1 x hx id).trans (hG0.1 x hx hd hm hb hs)),
        by have := hG0.2.1; omega, by have := hG0.2.2.1; omega, fun x hx1 hx2 => (hS2 x hx1 hx2).trans ((hS1 x hx1 hx2).trans (hG0.2.2.2 x hx1 hx2))⟩
      by_cases hRS : remS > 0
      · simp only [hRS, ↓reduceIte] at h2
        obtain ⟨_, c1, hc1, h2⟩ := bind_ok_elim h2; have hsc1 := UserSecurity.storeU64_ok_pure hc1; subst c1
        obtain ⟨_, c2, hc2, h2⟩ := bind_ok_elim h2; have hsc2 := UserSecurity.storeU64_ok_pure hc2
        obtain ⟨_, c3, hc3, h2⟩ := bind_ok_elim h2
        have hGc2 : Good c2 1096 := by rw [hsc2]; exact ⟨fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub _ 8 2 (by decide)).1 x hx).trans (hGb2.1 x hx hd hm hb hs)), hGb2.2.1, hGb2.2.2.1, fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2 x hx1).trans (((hWrSub _ 8 2 (by decide)).2 x hx1).trans (hGb2.2.2.2 x hx1 hx2))⟩
        exact hStep3 c3 _ (hStepTc true (by omega) hGc2 hc3) h2
      · simp only [hRS, ↓reduceIte] at h2
        by_cases hRB : remB > 0
        · simp only [hRB, ↓reduceIte] at h2
          obtain ⟨_, c1, hc1, h2⟩ := bind_ok_elim h2; have hsc1 := UserSecurity.storeU64_ok_pure hc1; subst c1
          obtain ⟨_, c2, hc2, h2⟩ := bind_ok_elim h2; have hsc2 := UserSecurity.storeU64_ok_pure hc2
          obtain ⟨_, c3, hc3, h2⟩ := bind_ok_elim h2
          have hGc2 : Good c2 1096 := by rw [hsc2]; exact ⟨fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub _ 8 3 (by decide)).1 x hx).trans (hGb2.1 x hx hd hm hb hs)), hGb2.2.1, hGb2.2.2.1, fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2 x hx1).trans (((hWrSub _ 8 3 (by decide)).2 x hx1).trans (hGb2.2.2.2 x hx1 hx2))⟩
          exact hStep3 c3 _ (hStepTc false (by omega) hGc2 hc3) h2
        · simp only [hRB, ↓reduceIte] at h2
          exact hStep3 b2 rem1 ⟨hGb2.1, hGb2.2.1, by have := hGb2.2.2.1; omega, hGb2.2.2.2⟩ (by simp only [rem1] at hr1 ⊢; simp only [hr1, ↓reduceIte]; exact h2)
    · simp only [rem1] at hr1; simp only [hr1, ↓reduceIte] at h2; cases h2
      exact ⟨hG0.1, by have := hG0.2.1; omega, by have := hG0.2.2.1; omega, hG0.2.2.2⟩
  let cBoth := if qty < (if cB < cS then cB else cS) then qty else (if cB < cS then cB else cS)
  by_cases hcB : cBoth > 0
  · simp only [cBoth] at hcB; simp only [hcB, ↓reduceIte] at k
    obtain ⟨_, a1, h1', k⟩ := bind_ok_elim k; have hs1' := UserSecurity.storeU64_ok_pure h1'; subst a1
    obtain ⟨_, a2, h2', k⟩ := bind_ok_elim k; have hs2' := UserSecurity.storeU8_ok_pure h2'; subst a2
    obtain ⟨_, a3, h3', k⟩ := bind_ok_elim k; have hs3' := UserSecurity.storeU64_ok_pure h3'
    obtain ⟨_, a4, h4', k⟩ := bind_ok_elim k
    have hGa3 : Good a3 56 := by
      rw [hs3']; exact ⟨fun x hx hd hm hb hs => ((hWrSub _ 16 _ (by decide)).1 x hx).trans (((hWrSub8 _ 9 awc (by decide)).1 x hx).trans (((hWrSub _ 8 1 (by decide)).1 x hx).trans (hGood13.1 x hx hd hm hb hs))),
        hGood13.2.1, hGood13.2.2.1, fun x hx1 hx2 => ((hWrSub _ 16 _ (by decide)).2 x hx1).trans (((hWrSub8 _ 9 awc (by decide)).2 x hx1).trans (((hWrSub _ 8 1 (by decide)).2 x hx1).trans (hGood13.2.2.2 x hx1 hx2)))⟩
    exact hStep2 a4 (hStepTc true (by omega) hGa3 h4') k
  · simp only [cBoth] at hcB; simp only [hcB, ↓reduceIte] at k
    exact hStep2 s13 ⟨hGood13.1, hGood13.2.1, by have := hGood13.2.2.1; omega, hGood13.2.2.2⟩ k

/-- **Op 11 (`handleTrade`) P1 slot preservation**: whenever `mkt ≠ mktB`, `leg[slotB]` on `mktB`
    and `magic`/`owner`/`dataLen` of `pKey` are 100% preserved across ALL trade modes `0..4`! -/
private theorem op11_pfl_leg_pres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    PflLegOrClosePres c metas signers ix progId pKey slotB sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  unfold Program.handleTrade at hCall
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix0, pid⟩, s0, hP6, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parse6_ok_pure hP6; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨ndD, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h1; subst s1
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; have ⟨ndM, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h2; subst s2
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have ⟨ndPL, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; have ⟨ndPS, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok h5; subst s5
  obtain ⟨ownerS, s6, h6, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.resolveDup_ok_pure h6; subst s6
  obtain ⟨_, s7, h7, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h8; subst s8
  obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireSigner_ok_pure h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h10; subst s10
  obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h12; subst s12
  obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨_, hPflNeK⟩ := ChainOpSplSwaps.requireKeyNe_ok h14; subst s14
  obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h16; subst s16
  obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have ⟨_, _, hPLLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have ⟨_, _, hPSLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h22; subst s22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h23; subst s23
  obtain ⟨mode, s24, h24, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h24; subst s24
  obtain ⟨qty, s25, h25, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h25; subst s25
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
    · obtain ⟨ep, s26, h26, k⟩ := bind_ok_elim hBr; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h26; subst s26; exact ⟨ep, k⟩
    · obtain ⟨_, s26, h26, k⟩ := bind_ok_elim hBr; cases h26; exact ⟨0, k⟩
  obtain ⟨_, s27, h27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h27; subst s27
  obtain ⟨nAcc, s28, h28, k⟩ := bind_ok_elim k; unfold numAccounts at h28; have ⟨_, _⟩ := UserSecurity.rawLoadU64_ok_pure h28; subst s28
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
    · obtain ⟨ts, s29, h29, k⟩ := bind_ok_elim hBr; have _ := UserSecurity.nextCursor_ok_pure h29; subst s29; exact ⟨ts, k⟩
    · obtain ⟨_, s29, h29, k⟩ := bind_ok_elim hBr; cases h29; exact ⟨0, k⟩
  obtain ⟨mktArr, s30, h30, k⟩ := bind_ok_elim k
  have hAl8 : (((8 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 8 := by decide
  have hAl40 : (((40 : UInt64) + 7) &&& (18446744073709551608 : UInt64)).toNat = 40 := by decide
  have hS30 : mktArr = s30.stackSp ∧ s30.stackSp.toNat = sPre.stackSp.toNat - 8 ∧ s30.mem = sPre.mem := by
    unfold stackAlloc rawStackAlloc at h30; dsimp only at h30; cases h30
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl8, hRes.1]; decide), hAl8], rfl⟩
  obtain ⟨_, s31, h31, k⟩ := bind_ok_elim k; have hs31 := UserSecurity.storeU64_ok_pure h31; subst s31
  obtain ⟨fCtx, s32, h32, k⟩ := bind_ok_elim k
  have hS32 : fCtx = s32.stackSp ∧ s32.stackSp.toNat = s30.stackSp.toNat - 40 ∧ s32.mem = (s30.writeU64 (mktArr + 0) mkt).mem := by
    unfold stackAlloc rawStackAlloc at h32; dsimp only at h32; cases h32
    change _ = _ ∧ (s30.stackSp - _).toNat = _ ∧ _
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl40, hS30.2.1, hRes.1]; decide), hAl40], rfl⟩
  obtain ⟨_, s33, h33, k⟩ := bind_ok_elim k; have hs33 := UserSecurity.storeU64_ok_pure h33; subst s33
  obtain ⟨_, s34, h34, k⟩ := bind_ok_elim k; have hs34 := UserSecurity.storeU64_ok_pure h34; subst s34
  obtain ⟨_, s35, h35, k⟩ := bind_ok_elim k; have hs35 := UserSecurity.storeU64_ok_pure h35; subst s35
  obtain ⟨_, s36, h36, k⟩ := bind_ok_elim k; have hs36 := UserSecurity.storeU64_ok_pure h36; subst s36
  obtain ⟨_, s37, h37, k⟩ := bind_ok_elim k; have hs37 := UserSecurity.storeU64_ok_pure h37; subst s37
  obtain ⟨args, s38, h38, k⟩ := bind_ok_elim k
  have hS38 : args = s38.stackSp ∧ s38.stackSp.toNat = s32.stackSp.toNat - 40 ∧
      s38.mem = (((((s32.writeU64 (fCtx + 0) pid).writeU64 (fCtx + 8) mktArr).writeU64 (fCtx + 16) 1).writeU64 (fCtx + 24) trStart).writeU64 (fCtx + 32) (if nAcc > 6 then nAcc - 6 else 0)).mem := by
    unfold stackAlloc rawStackAlloc at h38; dsimp only at h38; cases h38
    change _ = _ ∧ (s32.stackSp - _).toNat = _ ∧ _
    exact ⟨rfl, by rw [u64_sub_nw (by rw [hAl40, hS32.2.1, hS30.2.1, hRes.1]; decide), hAl40], rfl⟩
  obtain ⟨_, s39, h39, k⟩ := bind_ok_elim k; have hs39 := UserSecurity.storeU64_ok_pure h39; subst s39
  obtain ⟨_, s40, h40, k⟩ := bind_ok_elim k; have hs40 := UserSecurity.storeU64_ok_pure h40; subst s40
  obtain ⟨_, s41, h41, k⟩ := bind_ok_elim k; have hs41 := UserSecurity.storeU8_ok_pure h41; subst s41
  obtain ⟨_, s42, h42, k⟩ := bind_ok_elim k; have hs42 := UserSecurity.storeU64_ok_pure h42; subst s42
  obtain ⟨_, s43, h43, k⟩ := bind_ok_elim k; have hs43 := UserSecurity.storeU64_ok_pure h43; subst s43
  obtain ⟨_, s44, h44, k⟩ := bind_ok_elim k; have hs44 := UserSecurity.storeU64_ok_pure h44
  have hSM : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hHiEq : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoEq : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hSp44 : s44.stackSp.toNat = sPre.stackSp.toNat - 88 := by
    rw [hs44]; change s38.stackSp.toNat = _; rw [hS38.2.1, hS32.2.1, hS30.2.1]; omega
  have hArgsNat : args.toNat = sPre.stackSp.toNat - 88 := by rw [hS38.1, hS38.2.1, hS32.2.1, hS30.2.1]; omega
  have hFcNat : fCtx.toNat = sPre.stackSp.toNat - 48 := by rw [hS32.1, hS32.2.1, hS30.2.1]; omega
  have hMaNat : mktArr.toNat = sPre.stackSp.toNat - 8 := by rw [hS30.1, hS30.2.1]
  have hWrSt64 : ∀ (st : SvmState) (p v x : UInt64), p.toNat + 8 ≤ ACC_MEM_LO.toNat → ACC_MEM_LO.toNat ≤ x.toNat →
      (st.writeU64 p v).mem x = st.mem x := fun st p v x hp hx =>
    UserSecurity.mem_writeU64_outside_pure st p x v (by omega) (fun hin => by omega)
  have hWrSt8 : ∀ (st : SvmState) (p : UInt64) (v : UInt8) (x : UInt64), p.toNat + 1 ≤ ACC_MEM_LO.toNat → ACC_MEM_LO.toNat ≤ x.toNat →
      (st.writeU8 p v).mem x = st.mem x := fun st p v x hp hx =>
    mem_writeU8_outside st p x v (fun hin => by unfold inSpan at hin; have : (1 : UInt64).toNat = 1 := rfl; omega)
  have hAcc44 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → s44.mem x = sPre.mem x := fun x hx => by
    rw [hs44]
    have hO : ∀ (base off : UInt64), base.toNat + off.toNat + 8 ≤ ACC_MEM_LO.toNat → (base + off).toNat + 8 ≤ ACC_MEM_LO.toNat :=
      fun base off h => by rw [u64_add_nw (by omega)]; exact h
    rw [hWrSt64 _ _ _ x (hO args 32 (by rw [hArgsNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO args 24 (by rw [hArgsNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO args 16 (by rw [hArgsNat, hRes.1]; decide)) hx,
        hWrSt8  _ _ _ x (by rw [u64_add_nw (by rw [hArgsNat, hRes.1]; decide), hArgsNat, hRes.1]; decide) hx,
        hWrSt64 _ _ _ x (hO args 8 (by rw [hArgsNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO args 0 (by rw [hArgsNat, hRes.1]; decide)) hx,
        hS38.2.2,
        hWrSt64 _ _ _ x (hO fCtx 32 (by rw [hFcNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO fCtx 24 (by rw [hFcNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO fCtx 16 (by rw [hFcNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO fCtx 8 (by rw [hFcNat, hRes.1]; decide)) hx,
        hWrSt64 _ _ _ x (hO fCtx 0 (by rw [hFcNat, hRes.1]; decide)) hx,
        hS32.2.2,
        hWrSt64 _ _ _ x (hO mktArr 0 (by rw [hMaNat, hRes.1]; decide)) hx,
        hS30.2.2]
  have hArgs0 : s44.readU64 args = AccountView.keyPtr mkt := by
    rw [hs44]
    have hO : ∀ (off : UInt64), 8 ≤ off.toNat → off.toNat ≤ 32 →
        ∀ (st : SvmState) (v : UInt64), (st.writeU64 (args + off) v).readU64 args = st.readU64 args := fun off h8 h32 st v =>
      readU64_eq_of_memEqRange (by rw [hArgsNat, hRes.1]; decide) fun x hx =>
        UserSecurity.mem_writeU64_outside_pure st _ x v (by rw [u64_add_nw (by rw [hArgsNat, hRes.1]; omega), hArgsNat, hRes.1]; omega)
          (fun hin => by unfold inSpan at hx; rw [u64_add_nw (by rw [hArgsNat, hRes.1]; omega)] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)
    have hO8 : ∀ (st : SvmState) (v : UInt8), (st.writeU8 (args + 9) v).readU64 args = st.readU64 args := fun st v =>
      readU64_eq_of_memEqRange (by rw [hArgsNat, hRes.1]; decide) fun x hx =>
        mem_writeU8_outside st _ x v (fun hin => by unfold inSpan at hx hin; rw [u64_add_nw (by rw [hArgsNat, hRes.1]; decide)] at hin; have : (9 : UInt64).toNat = 9 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    rw [hO 32 (by decide) (by decide), hO 24 (by decide) (by decide), hO 16 (by decide) (by decide), hO8, hO 8 (by decide) (by decide),
        show args + 0 = args from u64_add_0 args, UserSecurity.readU64_writeU64_same_pure]
  obtain ⟨n, h0, hRD, hRM, hRPL, _, hRPS, _⟩ := UserSecurity.parse6_reach hP6
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jpL, hjpL, hPLEq, _, hndPLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPL
  obtain ⟨jpS, hjpS, hPSEq, _, hndPSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRPS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndPL := hndPLFn ndPL; have hndPS := hndPSFn ndPS
  subst hDEq; subst hMEq; subst hPLEq; subst hPSEq
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen
  have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hPLSz := slot_size_of_readU64 hB hjpL hndPL hPLLen
  have hPSSz := slot_size_of_readU64 hB hjpS hndPS hPSLen
  have hdm : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  have hdpL : jd ≠ jpL := fun h => by subst h; rw [hDSz] at hPLSz; exact absurd hPLSz (by decide)
  have hdpS : jd ≠ jpS := fun h => by subst h; rw [hDSz] at hPSSz; exact absurd hPSSz (by decide)
  have hmpL : jm ≠ jpL := fun h => by subst h; rw [hMSz] at hPLSz; exact absurd hPLSz (by decide)
  have hmpS : jm ≠ jpS := fun h => by subst h; rw [hMSz] at hPSSz; exact absurd hPSSz (by decide)
  have hpLS : jpL ≠ jpS := fun h => by subst h; exact hPflNeK rfl
  have hVL2 := slot_to_valid_layout2 (progId := progId) hB hjd hjm hjpL hjpS hdm hdpL hdpS hmpL hmpS hpLS hndD hndM hndPL hndPS hDSz hMSz hPLSz hPSSz
  have hKeyDisj := slot_keyPtr_disj_layout2 (progId := progId) hB hjd hjm hjpL hjpS hdm hmpL hmpS hndD hndM hndPL hndPS hDSz hMSz hPLSz hPSSz
  apply pflLegOrClosePres_of_prot
  intro j hj hnd hkj x hx
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.2.1
  have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd hSzJ hSlotB hx
  have hNeD : j ≠ jd := fun h => by subst h; rw [hSzJ] at hDSz; exact absurd hDSz (by decide)
  have hNeM : j ≠ jm := fun h => by subst h; rw [hSzJ] at hMSz; exact absurd hMSz (by decide)
  have hNotD := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd hNeD hnd hndD hxIn (by rw [hDSz]; omega)
  have hNotM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hNeM hnd hndM hxIn (by rw [hMSz]; omega)
  have hSlU : (UInt64.ofNat slotB).toNat < MAX_LEGS.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]; exact hSlotB
  have hMktKeyNe : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) ≠ mktB := by
    rw [(serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1]; exact hNoMktB _ (List.getElem_mem hjm)
  by_cases hHit : j = jpL ∨ j = jpS
  · have ⟨hActS, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
    have hPOr : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL) ∨
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS) :=
      hHit.elim (fun h => Or.inl (by subst h; rfl)) (fun h => Or.inr (by subst h; rfl))
    have hAct44 : s44.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.active) ≠ 0 := by
      have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 :=
        hPOr.elim (fun h => h ▸ hVL2.l1.pHi) (fun h => h ▸ hVL2.l2.pHi)
      have hPLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat :=
        hPOr.elim (fun h => h ▸ UInt64.le_iff_toNat_le.mp hVL2.l1.pLo) (fun h => h ▸ UInt64.le_iff_toNat_le.mp hVL2.l2.pLo)
      have hLpN := legPtrAt_toNat hPNW hSlU
      change s44.mem _ ≠ 0
      rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0, hAcc44 _ (by rw [hLpN]; unfold legByteOff; omega)]
      change sPre.mem _ ≠ 0 at hActS; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActS; exact hActS
    have hMkNe44 : LeanSVM.Verify.readPubkey s44 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.market) ≠
        LeanSVM.Verify.readPubkey s44 (s44.readU64 args) := by
      rw [hArgs0]
      have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 :=
        hPOr.elim (fun h => h ▸ hVL2.l1.pHi) (fun h => h ▸ hVL2.l2.pHi)
      have hPLo : ACC_MEM_LO.toNat ≤ (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat :=
        hPOr.elim (fun h => h ▸ UInt64.le_iff_toNat_le.mp hVL2.l1.pLo) (fun h => h ▸ UInt64.le_iff_toNat_le.mp hVL2.l2.pLo)
      have hLpN := legPtrAt_toNat hPNW hSlU; have hLpHi := legPtrAt_nw hPNW hSlU
      have hOff := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) (b := LegOff.market)
        (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have h1 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := s44) (s2 := sPre) (by rw [hOff, hLpN]; unfold legByteOff; omega)
        (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun y hy _ => hAcc44 y hy)
      have h2 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := s44) (s2 := sPre) hKeyDisj.1 (Nat.le_of_lt hKeyDisj.2.1) (fun y hy _ => hAcc44 y hy)
      rw [h1, h2, hMktS]; exact Ne.symm hMktKeyNe
    have hCore : (∀ y, inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) PflOff.legStride.toNat y → sPost.mem y = s44.mem y) ∧
        (∀ y, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 y → sPost.mem y = s44.mem y) ∧
        (∀ y, ACC_MEM_LO.toNat ≤ y.toNat →
          ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat y →
          ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat y →
          ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)) PflOff.size.toNat y →
          ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)) PflOff.size.toNat y →
          sPost.mem y = s44.mem y) := by
      by_cases hm4 : (mode == 4) = true
      · simp only [hm4, ↓reduceIte] at k
        have hT := tradeNettedCore_preserves_other_leg hVL2 (by rw [hSp44, hRes.1]; decide) (by rw [hSp44, hRes.1]; decide)
          hSlU hPOr hAct44 hMkNe44 (by rw [hArgs0]; exact hKeyDisj) k
        exact ⟨hT.1, hT.2.1, hT.2.2.1⟩
      · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at k
        have hT := tradeCore_preserves_other_leg hVL2 (by rw [hSp44, hRes.1]; decide) (by rw [hSp44, hRes.1]; decide)
          hSlU hPOr hAct44 hMkNe44 (by rw [hArgs0]; exact ⟨hKeyDisj.1, hKeyDisj.2.1, fun y hy => ⟨(hKeyDisj.2.2 y hy).2.2.1, (hKeyDisj.2.2 y hy).2.2.2⟩⟩) k
        exact ⟨hT.1, hT.2.1, hT.2.2.1⟩
    rcases hx with h40 | h80 | hM4 | hLeg
    · have hNotPL : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)) PflOff.size.toNat x := by
        rcases hHit with rfl | rfl
        · exact not_in_own_data_of_hdr (progId := progId) hB hj hnd (Or.inl h40)
        · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpL hpLS.symm hnd hndPL hxIn (by rw [hPLSz]; omega)
      have hNotPS : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)) PflOff.size.toNat x := by
        rcases hHit with rfl | rfl
        · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpS hpLS hnd hndPS hxIn (by rw [hPSSz]; omega)
        · exact not_in_own_data_of_hdr (progId := progId) hB hj hnd (Or.inl h40)
      exact (hCore.2.2 x hxLo hNotD hNotM hNotPL hNotPS).trans (hAcc44 x hxLo)
    · have hNotPL : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)) PflOff.size.toNat x := by
        rcases hHit with rfl | rfl
        · exact not_in_own_data_of_hdr (progId := progId) hB hj hnd (Or.inr h80)
        · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpL hpLS.symm hnd hndPL hxIn (by rw [hPLSz]; omega)
      have hNotPS : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)) PflOff.size.toNat x := by
        rcases hHit with rfl | rfl
        · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpS hpLS hnd hndPS hxIn (by rw [hPSSz]; omega)
        · exact not_in_own_data_of_hdr (progId := progId) hB hj hnd (Or.inr h80)
      exact (hCore.2.2 x hxLo hNotD hNotM hNotPL hNotPS).trans (hAcc44 x hxLo)
    · exact (hCore.2.1 x hM4).trans (hAcc44 x hxLo)
    · exact (hCore.1 x hLeg).trans (hAcc44 x hxLo)
  · have hNePL : j ≠ jpL := fun h => hHit (Or.inl h)
    have hNePS : j ≠ jpS := fun h => hHit (Or.inr h)
    have hNotPL := not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpL hNePL hnd hndPL hxIn (by rw [hPLSz]; omega)
    have hNotPS := not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjpS hNePS hnd hndPS hxIn (by rw [hPSSz]; omega)
    have hAllOut : ∀ y, ACC_MEM_LO.toNat ≤ y.toNat →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat y →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat y →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpL)) PflOff.size.toNat y →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jpS)) PflOff.size.toNat y →
        sPost.mem y = s44.mem y := by
      by_cases hm4 : (mode == 4) = true
      · simp only [hm4, ↓reduceIte] at k
        exact (tradeNettedCore_frame_outside hVL2 (by rw [hSp44, hRes.1]; decide) (by rw [hSp44, hRes.1]; decide) k).1
      · simp only [hm4, Bool.false_eq_true, ↓reduceIte] at k
        exact (tradeCore_frame_outside hVL2 (by rw [hSp44, hRes.1]; decide) (by rw [hSp44, hRes.1]; decide) k).1
    exact (hAllOut x hxLo hNotD hNotM hNotPL hNotPS).trans (hAcc44 x hxLo)

private theorem cfs_op12_tail {R : UInt64 → Prop}
    {mData fData slotIdx curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode : UInt8}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 64 (do
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot
      Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  have hLgNW := legPtrAt_nw hPNW hSl
  have hTail2 : CpiFreeSpec R 64 (do
      Program.syncLegMargins mData fData slotIdx curSlot
      Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) :=
    cfs_bind_le (d1 := 40) (d2 := 24) (by omega)
      (cfs_syncLegMargins_hdr_leg hPNW hSl hH hL) fun _ =>
    cfs_le (by omega) <| cfs_bind0 (cfs_freeLegIfEmpty_hdr_leg hPNW hSl hH hL) fun _ => cfs_log64 _ _ _ _ _
  apply cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLgNW) (by decide) hL); intro _
  exact cfs_ite
    (fun _ => cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLgNW) (by decide) hL) fun _ =>
      cfs_bind0 (cfs_subU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ => hTail2)
    (fun _ => hTail2)

private theorem cfs_op12_mode0 {R : UInt64 → Prop}
    {mData fData slotIdx curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode side : UInt8}
    (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 128 (do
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
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  apply cfs_bind0 (cfs_loadU64 _ _); intro oiL; apply cfs_bind0 (cfs_loadU64 _ _); intro oiS
  apply cfs_bind0 (cfs_loadU64 _ _); intro rL; apply cfs_bind0 (cfs_loadU64 _ _); intro rS
  apply cfs_have; apply cfs_have; apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 120) (by omega) (cfs_proportionalOiForRawU64 _ _ _); intro effProp
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rL'
  apply cfs_bind0 (cfs_checkedSub64 _ _ _); intro rS'
  have hAfterEff : ∀ eff : UInt64, CpiFreeSpec R 88 (do
      let oiL' := oiL - eff; let oiS' := oiS - eff
      SolanaM.require (oiL' <= rL' && oiS' <= rS') PErr.invalidParams
      storeU64 mData MktOff.oiLong oiL'; storeU64 mData MktOff.oiShort oiS'
      storeU64 mData MktOff.rawBasisLong rL'; storeU64 mData MktOff.rawBasisShort rS'
      storeU64 mData MktOff.adlLong (← Program.deriveAdlU64 oiL' rL'); storeU64 mData MktOff.adlShort (← Program.deriveAdlU64 oiS' rS')
      if rL' == 0 && rS' == 0 && (← loadU64 mData MktOff.totalPosPnl) == 0 then storeU8 mData MktOff.deficitMode 0
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := fun _ =>
    cfs_have <| cfs_have <| cfs_bind0 (cfs_require _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind_le (d1 := 8) (d2 := 80) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind_le (d1 := 8) (d2 := 72) (by omega) (cfs_deriveAdlU64 _ _) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ =>
    cfs_bind0 (cfs_loadU64 _ _) fun _ =>
    cfs_le (by omega) <| cfs_ite
      (fun _ => cfs_bind0 (cfs_storeU8_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ => cfs_op12_tail hMNW hPNW hSl hM hH hL)
      (fun _ => cfs_op12_tail hMNW hPNW hSl hM hH hL)
  apply cfs_ite _ (fun _ => cfs_le (by omega) (hAfterEff _)); intro _
  apply cfs_have
  apply cfs_bind_le (d1 := 8) (d2 := 112) (by omega) (cfs_deriveAdlU64 _ _); intro _
  apply cfs_bind_le (d1 := 8) (d2 := 104) (by omega) (cfs_deriveAdlU64 _ _); intro _
  exact cfs_ite (fun _ => cfs_le (by omega) (hAfterEff _)) (fun _ => cfs_le (by omega) (hAfterEff _))

private theorem cfs_op12_mode1_after_alloc {R : UInt64 → Prop}
    {dData mData fData lData freshCtx slotIdx liqSlot curSlot mid rawClose liqFee shortfall remRaw : UInt64} {mode side : UInt8}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64) (hMNW : mData.toNat + MktOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hLPNW : lData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hSl : slotIdx.toNat < MAX_LEGS.toNat) (hLSl : liqSlot.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x) (hM : ∀ x, inSpanNat mData MktOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x) (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x)
    (hLH : ∀ x, inPflHdr4 lData x → R x) (hLL : ∀ x, inSpanNat (Program.legPtrAt lData liqSlot) PflOff.legStride.toNat x → R x) :
    CpiFreeSpec R 384 (do
      let liqLp := Program.legPtrAt lData liqSlot
      let liqSide ← loadU8 liqLp LegOff.side
      SolanaM.require (liqSide == SIDE_FLAT || liqSide == side) PErr.invalidSide
      let _ ← Program.settleAndRefreshLeg dData mData lData liqSlot curSlot false false
      if liqSide == SIDE_FLAT then do
        storeU8 liqLp LegOff.side side
        storeU64 liqLp LegOff.entryK (← loadU64 mData (if side == SIDE_LONG then MktOff.kLong else MktOff.kShort))
        Program.addU64At mData MktOff.activeLegs 1
      Program.addU64At liqLp LegOff.rawBasis rawClose
      Program.syncLegMargins mData lData liqSlot curSlot
      Program.requirePortfolioIm lData freshCtx curSlot
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) := by
  have hLLgNW := legPtrAt_nw hLPNW hLSl
  apply cfs_have; apply cfs_bind0 (cfs_loadU8 _ _); intro liqSide; apply cfs_bind0 (cfs_require _ _); intro _
  apply cfs_bind_le (d1 := 56) (d2 := 328) (by omega)
    (cfs_settleAndRefreshLeg_hdr_leg false false hDNW hMNW hLPNW hLSl hD hM hLH hLL); intro _
  have hAfterFlat : CpiFreeSpec R 328 (do
      Program.addU64At (Program.legPtrAt lData liqSlot) LegOff.rawBasis rawClose
      Program.syncLegMargins mData lData liqSlot curSlot; Program.requirePortfolioIm lData freshCtx curSlot
      storeU64 (Program.legPtrAt fData slotIdx) LegOff.rawBasis remRaw
      if remRaw == 0 then do storeU8 (Program.legPtrAt fData slotIdx) LegOff.side SIDE_FLAT; Program.subU64At mData MktOff.activeLegs 1
      Program.syncLegMargins mData fData slotIdx curSlot; Program.freeLegIfEmpty fData slotIdx
      log64 EvtTag.liquidate ((mid <<< 8) ||| mode.toUInt64) rawClose liqFee shortfall) :=
    cfs_bind0 (cfs_addU64At_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLLgNW) (by decide) hLL) fun _ =>
    cfs_bind_le (d1 := 40) (d2 := 288) (by omega) (cfs_syncLegMargins_hdr_leg hLPNW hLSl hLH hLL) fun _ =>
    cfs_bind_le (d1 := 192) (d2 := 96) (by omega) (cfs_requirePortfolioIm _ _ _) fun _ =>
    cfs_le (by omega) (cfs_op12_tail hMNW hPNW hSl hM hH hL)
  exact cfs_ite
    (fun _ => cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLLgNW) (by decide) hLL) fun _ =>
      cfs_bind0 (cfs_loadU64 _ _) fun _ =>
      cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLLgNW) (by decide) hLL) fun _ =>
      cfs_bind0 (cfs_addU64At_in (sz := MktOff.size.toNat) hMNW (by decide) hM) fun _ => hAfterFlat)
    (fun _ => hAfterFlat)

private theorem op12_trail_elim {n tokP : Ptr} {mode : UInt8} {s s' : SvmState}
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

private theorem op12_remRaw_elim {R : UInt64 → Prop} {mData remRaw adlSide markP availCap liqFee posPnl : UInt64}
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

private theorem op12_liqFee_elim {R : UInt64 → Prop}
    {dex vp mint liqTok tokP fData dData slotIdx freeCap legLock liqFee : UInt64}
    {sPre q16 s' : SvmState} {k : SolanaM Unit}
    (hDNW : dData.toNat + DexOff.size.toNat ≤ 2 ^ 64)
    (hPNW : fData.toNat + PflOff.size.toNat < 2 ^ 64) (hSl : slotIdx.toNat < MAX_LEGS.toNat)
    (hD : ∀ x, inSpanNat dData DexOff.size.toNat x → R x)
    (hH : ∀ x, inPflHdr4 fData x → R x)
    (hL : ∀ x, inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x → R x)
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
    have hPflHdrNW : fData.toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
    have hLgNW := legPtrAt_nw hPNW hSl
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
        have ⟨cv1, _, lev1, drv1, mv1⟩ := (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLgNW) (by decide) (R := R) hL).2 u1 () v1 (Nat.zero_le _) hi1 hv1
        obtain ⟨_, u2, hv2, hf⟩ := bind_ok_elim hf
        have ⟨cv2, _, lev2, drv2, mv2⟩ := (cfs_subU64At_hdr4 hPflHdrNW (by decide) (R := R) hH).2 v1 () u2 (Nat.zero_le _) (by omega) hv2
        exact hCommon u2 (cv2.trans (cv1.trans cu1)) (by omega) (by omega) (fun x hx hN => (mv2 x hx hN).trans ((mv1 x hx hN).trans (mu1 x hx hN))) hf
      · simp only [hfl, ↓reduceIte] at hf
        exact hCommon u1 cu1 lo1 hi1 mu1 hf
    by_cases hff : (if liqFee < freeCap then liqFee else freeCap) > 0
    · simp only [hff, ↓reduceIte] at h
      obtain ⟨_, u1, hu1, h⟩ := bind_ok_elim h
      have ⟨cu1, _, leu1, dru1, mu1⟩ := (cfs_storeU64_hdr4 hPflHdrNW (by decide) (R := R) hH).2 q16 () u1 (Nat.zero_le _) hSpHi hu1
      exact hAfterFree u1 (cu1.trans hCpi) (by omega) (by omega) (fun x hx hN => (mu1 x hx hN).trans (hMemQ16 x hx hN)) h
    · simp only [hff, ↓reduceIte] at h
      exact hAfterFree q16 hCpi hSpLo hSpHi hMemQ16 h
  · simp only [hPos, ↓reduceIte] at h
    exact ⟨q16, by omega, hSpHi, Or.inl hMemQ16, h⟩

theorem op12_phase12
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    let sPre := serializeTx c metas signers ix progId
    ∃ (n : UInt64) (dex mkt pfl liqTok _mint vp tokP : AccountView) (ixS : LeanSVM.ByteSlice) (pid : Ptr)
      (freshCtx slotIdx curSlot mid rawClose remRaw liqFee shortfall : UInt64) (mode side : UInt8) (sMid : SvmState),
      let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
      let R12 : UInt64 → Prop := fun x =>
        inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨
        inPflHdr4 fData x ∨ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x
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
      LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) ∧
      1800 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ a, UserSecurity.AccInTx n dex sPre a → sPre.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R12 x) ∧
      ((∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → sMid.mem x = sPre.mem x) ∨
       (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr vp) = splTokenProgId ∧
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr liqTok) = splTokenProgId ∧
        ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → ¬ inSpanNat vp 253 x → ¬ inSpanNat liqTok 253 x → sMid.mem x = sPre.mem x)) ∧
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
  have hs15 : s15 = sPre := by unfold Program.loadOptU8 at h15; rcases ite_ok_elim h15 with ⟨_, h⟩ | ⟨_, h⟩; exact (UserSecurity.loadU8_ok_pure h).2; cases h; rfl
  subst hs15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16
  obtain ⟨reqQty, s17, h17, k⟩ := bind_ok_elim k
  have hs17 : s17 = sPre := by unfold Program.loadOptU64 at h17; rcases ite_ok_elim h17 with ⟨_, h⟩ | ⟨_, h⟩; exact (UserSecurity.loadU64_ok_pure h).2; cases h; rfl
  subst hs17
  obtain ⟨_, s18, h18, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h18; subst s18
  obtain ⟨_, s19, h19, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h19; subst s19
  obtain ⟨_, s20, h20, k⟩ := bind_ok_elim k; have _ := UserSecurity.requireWritable_ok_pure h20; subst s20
  obtain ⟨_, s21, h21, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h21; subst s21
  obtain ⟨_, s22, h22, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h22; subst s22
  obtain ⟨_, s23, h23, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h23; subst s23
  obtain ⟨_, s24, h24, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h24; subst s24
  obtain ⟨_, s25, h25, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.requireKeyEq_ok_pure h25; subst s25
  obtain ⟨_, s26, h26, k⟩ := bind_ok_elim k; have ⟨_, _, _, hTokId⟩ := ChainOpSplSwaps.checkDexVaultAndMint_ok h26; subst s26
  obtain ⟨_, s27, h27, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := ChainOpSplSwaps.requireKeyNe_ok h27; subst s27
  obtain ⟨_, s28, h28, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h28; subst s28
  obtain ⟨_, s29, h29, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h29; subst s29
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
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  obtain ⟨curSlot, p1, hp1, kp1⟩ := bind_ok_elim k
  have ⟨c1, _, le1, dr1, m1⟩ := (cfs_getClockSlot (R := fun _ => False)).2 sPre curSlot p1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hp1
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
  obtain ⟨_, p6, hp6, kp6⟩ := bind_ok_elim kp5; have ⟨hsp6, hMkEqU⟩ := UserSecurity.requireKeyEq_ok_pure hp6; rw [hsp6] at kp6
  have hMkEqPre : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey sPre (Program.legPtrAt fData slotIdx + LegOff.market) := by
    have hK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
    have hLN := legPtrAt_toNat hPNW hLt8; have hLHi := legPtrAt_nw hPNW hLt8
    have hOff := u64_add_nw (a := Program.legPtrAt fData slotIdx) (b := LegOff.market) (by dsimp only [fData]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    have hToV : LeanSVM.Verify.readPubkey p1 (AccountView.keyPtr mkt) = LeanSVM.Verify.readPubkey p1 (Program.legPtrAt fData slotIdx + LegOff.market) := by
      unfold UserSecurity.readPubkey at hMkEqU; unfold LeanSVM.Verify.readPubkey; injection hMkEqU with w0 w1 w2 w3; rw [w0, w1, w2, w3]
    have h1' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := p1) (s2 := sPre) (by rw [hK]; omega) (by rw [hK]; omega) (fun y hy _ => m1 y hy id)
    have h2' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := p1) (s2 := sPre) (by dsimp only [fData] at hOff ⊢; rw [hOff, hLN, ChainOpSplSwaps.dataPtr_toNat (by omega)]; unfold legByteOff; omega) (by dsimp only [fData] at hOff ⊢; rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) (fun y hy _ => m1 y hy id)
    rwa [h1', h2'] at hToV
  obtain ⟨side, p7, hp7, kp7⟩ := bind_ok_elim kp6; rw [(UserSecurity.loadU8_ok_pure hp7).2] at kp7
  obtain ⟨rawB, p8, hp8, kp8⟩ := bind_ok_elim kp7; rw [(UserSecurity.loadU64_ok_pure hp8).2] at kp8
  obtain ⟨_, p9, hp9, kp9⟩ := bind_ok_elim kp8; rw [(UserSecurity.require_ok_elim hp9).2] at kp9
  let R12 : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨
    inPflHdr4 fData x ∨ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x
  obtain ⟨shortfall, p10, hp10, kp10⟩ := bind_ok_elim kp9
  have ⟨c10, _, le10, dr10, m10⟩ := (cfs_settleAndRefreshLeg_hdr_leg (R := R12) false true hDNW hMNW hPNW hLt8
    (fun _ => Or.inl) (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))).2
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
  have ⟨c16, _, le16, dr16, m16⟩ := (cfs_storeU64_stack (R := R12) (base := mktArr) (off := 0) (v := mkt) (by have : (0 : UInt64).toNat = 0 := rfl; omega)).2 p15 () p16 (Nat.zero_le _) (by omega) hp16
  obtain ⟨trailStart, trailCnt, kp17⟩ := op12_trail_elim kp16
  obtain ⟨freshCtx, p18, hp18, kp18⟩ := bind_ok_elim kp17
  have hP16Sp : 31000 ≤ p16.stackSp.toNat ∧ p16.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨c18, le18, dr18, hFc40, m18⟩ : p18.cpiHandler = p16.cpiHandler ∧ p18.stackSp.toNat ≤ p16.stackSp.toNat ∧ p16.stackSp.toNat ≤ p18.stackSp.toNat + 40 ∧ freshCtx.toNat + 40 ≤ STACK_MEM_HI.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → p18.mem x = p16.mem x) := by
    unfold stackAlloc rawStackAlloc at hp18; cases hp18
    have hSub := u64_sub_nw (a := p16.stackSp) (b := (40 + 7) &&& 18446744073709551608) (by rw [hAl40]; omega)
    exact ⟨rfl, by dsimp only; rw [hSub, hAl40]; omega, by dsimp only; rw [hSub, hAl40]; omega, by rw [hSub, hAl40]; omega, fun _ _ => rfl⟩
  have hStFc : ∀ (off v : UInt64), off.toNat + 8 ≤ 40 → CpiFreeSpec R12 0 (storeU64 freshCtx off v) := fun off v ho => cfs_storeU64_stack (base := freshCtx) (off := off) (v := v) (by omega)
  obtain ⟨_, q1, hq1, kq1⟩ := bind_ok_elim kp18; have ⟨cq1, _, leq1, drq1, mq1⟩ := (hStFc 0 _ (by decide)).2 p18 () q1 (Nat.zero_le _) (by omega) hq1
  obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨cq2, _, leq2, drq2, mq2⟩ := (hStFc 8 _ (by decide)).2 q1 () q2 (Nat.zero_le _) (by omega) hq2
  obtain ⟨_, q3, hq3, kq3⟩ := bind_ok_elim kq2; have ⟨cq3, _, leq3, drq3, mq3⟩ := (hStFc 16 _ (by decide)).2 q2 () q3 (Nat.zero_le _) (by omega) hq3
  obtain ⟨_, q4, hq4, kq4⟩ := bind_ok_elim kq3; have ⟨cq4, _, leq4, drq4, mq4⟩ := (hStFc 24 _ (by decide)).2 q3 () q4 (Nat.zero_le _) (by omega) hq4
  obtain ⟨_, q5, hq5, kq5⟩ := bind_ok_elim kq4; have ⟨cq5, _, leq5, drq5, mq5⟩ := (hStFc 32 _ (by decide)).2 q4 () q5 (Nat.zero_le _) (by omega) hq5
  obtain ⟨_, q6, hq6, kq6⟩ := bind_ok_elim kq5
  have hQ5Sp : 30000 ≤ q5.stackSp.toNat ∧ q5.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨cq6, _, leq6, drq6, mq6⟩ := (cfs_checkAllLegsFreshLoop (R := R12) fData freshCtx curSlot false 8 0 (by decide)).2 q5 () q6 (by omega) hQ5Sp.2 hq6
  obtain ⟨availCap, q7, hq7, kq7⟩ := bind_ok_elim kq6; rw [(UserSecurity.checkedAdd64_ok_pure hq7).2.2.2] at kq7
  obtain ⟨eq, q8, hq8, kq8⟩ := bind_ok_elim kq7; rw [(UserSecurity.checkedAdd64_ok_pure hq8).2.2.2] at kq8
  obtain ⟨_, q9, hq9, kq9⟩ := bind_ok_elim kq8; rw [(UserSecurity.require_ok_elim hq9).2] at kq9
  obtain ⟨markP, q10, hq10, kq10⟩ := bind_ok_elim kq9; rw [(UserSecurity.loadU64_ok_pure hq10).2] at kq10
  obtain ⟨adlSide, q11, hq11, kq11⟩ := bind_ok_elim kq10; rw [(UserSecurity.loadU64_ok_pure hq11).2] at kq11
  obtain ⟨closeEff, q12, hq12, kq12⟩ := bind_ok_elim kq11
  have hQ6Sp : 29000 ≤ q6.stackSp.toNat ∧ q6.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have ⟨cq12, _, leq12, drq12, mq12⟩ := (cfs_mulDiv64 (R := R12) _ adlSide ADL_ONE).2 q6 closeEff q12 (by omega) hQ6Sp.2 hq12
  obtain ⟨notional, q13, hq13, kq13⟩ := bind_ok_elim kq12
  have ⟨cq13, _, leq13, drq13, mq13⟩ := (cfs_mulDiv64Ceil (R := R12) closeEff markP POS_SCALE).2 q12 notional q13 (by omega) (by omega) hq13
  obtain ⟨liqBps, q14, hq14, kq14⟩ := bind_ok_elim kq13; rw [(UserSecurity.loadU64_ok_pure hq14).2] at kq14
  obtain ⟨maxFee, q15, hq15, kq15⟩ := bind_ok_elim kq14
  have ⟨cq15, _, leq15, drq15, mq15⟩ := (cfs_mulDiv64 (R := R12) notional liqBps BPS_DEN).2 q13 maxFee q15 (by omega) (by omega) hq15
  let rawClose : UInt64 := if shortfall > 0 || (freeCap == 0 && legLock == 0) || reqQty == 0 || reqQty >= rawB then rawB else reqQty
  let remRaw : UInt64 := rawB - rawClose
  let deficit : UInt64 := if legMm > eq then legMm - eq else 0
  let feeFloor : UInt64 := maxFee >>> 2
  let targetFee : UInt64 := if shortfall > 0 then maxFee else
    let g := if deficit > feeFloor then deficit else feeFloor
    if g < maxFee then g else maxFee
  let liqFee : UInt64 := if targetFee < availCap then targetFee else availCap
  obtain ⟨q16, cq16, leq16, drq16, mq16, kq16⟩ := op12_remRaw_elim (R := R12) (remRaw := remRaw) (liqFee := liqFee) (by omega) (by omega) kq15
  have hMemQ16 : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ R12 x → q16.mem x = sPre.mem x := fun x hx hN =>
    (mq16 x hx hN).trans ((mq15 x hx hN).trans ((mq13 x hx hN).trans ((mq12 x hx hN).trans ((mq6 x hx hN).trans
      ((mq5 x hx hN).trans ((mq4 x hx hN).trans ((mq3 x hx hN).trans ((mq2 x hx hN).trans ((mq1 x hx hN).trans
        ((m18 x hx).trans ((m16 x hx hN).trans ((m15 x hx).trans ((m10 x hx hN).trans (m1 x hx id))))))))))))))
  have hCpiQ16 : q16.cpiHandler = defaultCpiHandler :=
    cq16.trans (cq15.trans (cq13.trans (cq12.trans (cq6.trans (cq5.trans (cq4.trans (cq3.trans (cq2.trans (cq1.trans (c18.trans (c16.trans (c15.trans (c10.trans (c1.trans hRes.2.2.1))))))))))))))
  have hNotR12Hdr : ∀ a, UserSecurity.AccInTx n dex sPre a → sPre.mem a = ABI.nonDupMarker → ∀ x, inSpanNat a 88 x → ¬ R12 x := fun a hIn hNd x hx hr => by
    have ⟨hALo, _⟩ := (hWf n dex ixS pid h0).1 a hIn hNd
    have hD_ := ChainOpSplSwaps.dataPtr_toNat (a := dex) (by omega)
    have hM_ := ChainOpSplSwaps.dataPtr_toNat (a := mkt) (by omega)
    have hP_ := ChainOpSplSwaps.dataPtr_toNat (a := pfl) (by omega)
    rcases hr with hd | hm | hh | hl
    · by_cases heq : a = dex
      · subst heq; unfold inSpanNat at hx hd; rw [hD_] at hd; omega
      · have hD1 := (hWf n dex ixS pid h0).2 a dex hIn hRD hNd ndD heq; unfold inSpanNat at hx hd; rw [hD_] at hd; rw [hDLen] at hD1; rcases hD1.2 with d | d <;> omega
    · by_cases heq : a = mkt
      · subst heq; unfold inSpanNat at hx hm; rw [hM_] at hm; omega
      · have hD2 := (hWf n dex ixS pid h0).2 a mkt hIn hRM hNd ndM heq; unfold inSpanNat at hx hm; rw [hM_] at hm; rw [hMLen] at hD2; rcases hD2.2 with d | d <;> omega
    · by_cases heq : a = pfl
      · subst heq; unfold inSpanNat at hx; unfold inPflHdr4 at hh; rw [hP_] at hh; omega
      · have hD3 := (hWf n dex ixS pid h0).2 a pfl hIn hRP hNd ndP heq; unfold inSpanNat at hx; unfold inPflHdr4 at hh; rw [hP_] at hh; rw [hPLen] at hD3; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; rcases hD3.2 with d | d <;> omega
    · have hLN := legPtrAt_toNat hPNW hLt8
      by_cases heq : a = pfl
      · subst heq; unfold inSpanNat at hx hl; rw [hLN, hP_] at hl; unfold legByteOff at hl; omega
      · have hD3 := (hWf n dex ixS pid h0).2 a pfl hIn hRP hNd ndP heq; unfold inSpanNat at hx hl; rw [hLN, hP_] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; rw [hPLen] at hD3; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; rcases hD3.2 with d | d <;> omega
  have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  obtain ⟨sMid, hSpMLo, hSpMHi, hMidCase, kPost⟩ :=
    op12_liqFee_elim (R := R12) (liqFee := liqFee) hDNW hPNW hLt8
      (fun _ => Or.inl) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))
      hCpiQ16 (by omega) (by omega) hMemQ16
      hTLo (by omega) hVLo (by omega) hMintLo (by omega) hLTLo (by omega) hDLo (by omega)
      hTokId (fun a ha => by rcases ha with rfl | rfl | rfl; exact hNotR12Hdr _ hRT ndT; exact hNotR12Hdr _ hRV ndV; exact hNotR12Hdr _ hRLT ndLT) kq16
  exact ⟨n, dex, mkt, pfl, liqTok, mint, vp, tokP, ixS, pid, freshCtx, slotIdx, curSlot, mid, rawClose, remRaw, liqFee, shortfall, mode, side, sMid,
    h0, hn7, hCR0, hCR1, hCR2, hCR3, hCR5, hCR6, ndD, ndM, ndP, ndLT, ndV, ndT, hDLen, hMLen, hPLen, hLt8, hMkEqPre,
    hSpMLo, hSpMHi, hNotR12Hdr, hMidCase, kPost⟩

/-- Distinct cursor step indices `i ≠ j < n` always yield distinct account pointers in `serializeTx`. -/
theorem cursorReachable_ptr_ne
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    {n : UInt64} {dex ai aj : AccountView} {ixS : LeanSVM.ByteSlice} {pid : Ptr} {i j : Nat}
    (hB : AgaveTxBounds c metas signers ix)
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, dex, ixS, pid) (serializeTx c metas signers ix progId))
    (hi : i < n.toNat) (hj : j < n.toNat) (hne : i ≠ j)
    (hRi : UserSecurity.CursorReachableN dex (serializeTx c metas signers ix progId) i ai)
    (hRj : UserSecurity.CursorReachableN dex (serializeTx c metas signers ix progId) j aj) :
    ai ≠ aj := by
  have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
  have hAcc0 : accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 = Input.firstAccount ACC_MEM_LO := by
    have : accOffsetNat (txAccSpecs c metas signers) 0 = 0 := by cases (txAccSpecs c metas signers) <;> rfl
    unfold accPtr Input.firstAccount; rw [this]; exact u64_add_0 _
  rw [hv.parseIxOnly_valid] at h0; cases h0
  have hnEq : (UInt64.ofNat (txAccSpecs c metas signers).length).toNat = (txAccSpecs c metas signers).length := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by rw [txAccSpecs_length]; have := hB.1; omega)
  have hi' : i < (txAccSpecs c metas signers).length := by omega
  have hj' : j < (txAccSpecs c metas signers).length := by omega
  have hPi := ChainOpFrames.cursorReachable_accPtr hv i ai hi' (hAcc0 ▸ hRi)
  have hPj := ChainOpFrames.cursorReachable_accPtr hv j aj hj' (hAcc0 ▸ hRj)
  have hD := hv.slots_disjoint (i := i) (j := j) hi' hj' hne
  have hPos : ∀ k (hk : k < (txAccSpecs c metas signers).length), 8 ≤ ((txAccSpecs c metas signers)[k]'hk).stride.toNat := fun k hk => by
    have hSk := hv.slotsValid k hk; unfold ValidAccSlot at hSk
    cases hDk : ((txAccSpecs c metas signers)[k]'hk).isDup with
    | true => unfold SerializedAccSpec.stride; simp [hDk]
    | false => simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hSk; have := accStride_bounds _ hSk.2.2.2.2.2.2.2.2; unfold SerializedAccSpec.stride; simp only [hDk, Bool.false_eq_true, ↓reduceIte]; omega
  have := hPos i hi'; have := hPos j hj'
  intro hEq; rw [hPi, hPj] at hEq; have := congrArg UInt64.toNat hEq; rcases hD with d | d <;> omega

/-- **Op 12 (`handleLiquidate`) P1 slot preservation**: whenever `mktB ∉ metas`, `leg[slotB]` on `mktB`
    and `magic`/`owner`/`dataLen` of `pKey` are 100% preserved across BOTH mode 0 (ADL) AND mode 1 (takeover)! -/
private theorem op12_pfl_leg_pres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    PflLegOrClosePres c metas signers ix progId pKey slotB sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  obtain ⟨n, dex, mkt, pfl, liqTok, mint, vp, tokP, ixS, pid, freshCtx, slotIdx, curSlot, mid, rawClose, remRaw, liqFee, shortfall, mode, side, sMid,
    h0, hn7, hCR0, hCR1, hCR2, hCR3, hCR5, hCR6, ndD, ndM, ndP, ndLT, ndV, ndT, hDLen, hMLen, hPLen, hLt8, hMkEqPre,
    hSpMLo, hSpMHi, hNotR12Hdr, hMidCase, kPost⟩ := op12_phase12 hB hCall
  have hRD : UserSecurity.AccInTx n dex sPre dex := ⟨0, by omega, hCR0⟩
  have hRM : UserSecurity.AccInTx n dex sPre mkt := ⟨1, by omega, hCR1⟩
  have hRP : UserSecurity.AccInTx n dex sPre pfl := ⟨2, by omega, hCR2⟩
  have hRLT : UserSecurity.AccInTx n dex sPre liqTok := ⟨3, by omega, hCR3⟩
  have hRV : UserSecurity.AccInTx n dex sPre vp := ⟨5, by omega, hCR5⟩
  have hRT : UserSecurity.AccInTx n dex sPre tokP := ⟨6, by omega, hCR6⟩
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRD
  obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRP
  obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRLT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  have hDSz := slot_size_of_readU64 hB hjd hndD (hDEq ▸ hDLen)
  have hMSz := slot_size_of_readU64 hB hjm hndM (hMEq ▸ hMLen)
  have hPSz := slot_size_of_readU64 hB hjp hndP (hPEq ▸ hPLen)
  have ⟨hDLo, hDHi⟩ := (hWf n dex ixS pid h0).1 dex hRD ndD; have ⟨hMLo, hMHi⟩ := (hWf n dex ixS pid h0).1 mkt hRM ndM
  have ⟨hPLo, hPHi⟩ := (hWf n dex ixS pid h0).1 pfl hRP ndP; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ixS pid h0).1 liqTok hRLT ndLT
  have ⟨hVLo, hVHi⟩ := (hWf n dex ixS pid h0).1 vp hRV ndV; have ⟨hTLo, hTHi⟩ := (hWf n dex ixS pid h0).1 tokP hRT ndT
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
  let dData := AccountView.dataPtr dex; let mData := AccountView.dataPtr mkt; let fData := AccountView.dataPtr pfl
  let R12 : UInt64 → Prop := fun x =>
    inSpanNat dData DexOff.size.toNat x ∨ inSpanNat mData MktOff.size.toNat x ∨
    inPflHdr4 fData x ∨ inSpanNat (Program.legPtrAt fData slotIdx) PflOff.legStride.toNat x
  have hMidAgreeSlot : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
      ¬ R12 x → sMid.mem x = sPre.mem x := fun j hj hnd hOwnJ x hxIn hNR => by
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hxIn; omega
    rcases hMidCase with hA | ⟨hVOwn, hLTOwn, hB'⟩
    · exact hA x hxLo hNR
    · have hNeV : j ≠ jv := fun h => by
        subst h; have hIv := serializeTx_slot_info c metas signers ix progId hB hj hndV
        exact hNeSpl (hOwnJ.symm.trans (hIv.2.2.2.2.1.symm.trans (hVEq ▸ hVOwn)))
      have hNeLT : j ≠ jlt := fun h => by
        subst h; have hIlt := serializeTx_slot_info c metas signers ix progId hB hj hndLT
        exact hNeSpl (hOwnJ.symm.trans (hIlt.2.2.2.2.1.symm.trans (hLTEq ▸ hLTOwn)))
      have hNV := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv hNeV hnd hndV hxIn (by omega)
      have hNLT := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt hNeLT hnd hndLT hxIn (by omega)
      exact hB' x hxLo hNR (hVEq ▸ hNV) (hLTEq ▸ hNLT)
  have hProtNotR12 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey → ∀ x, InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB x → ¬ R12 x := fun j hj hnd hkj x hx hr => by
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.2.1
    have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd hSzJ hSlotB hx
    have hNeD : j ≠ jd := fun h => by subst h; rw [hSzJ] at hDSz; exact absurd hDSz (by decide)
    have hNeM : j ≠ jm := fun h => by subst h; rw [hSzJ] at hMSz; exact absurd hMSz (by decide)
    rcases hr with hd | hm | hh | hl
    · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd hNeD hnd hndD hxIn (by rw [hDSz]; omega) (hDEq ▸ hd)
    · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hNeM hnd hndM hxIn (by rw [hMSz]; omega) (hMEq ▸ hm)
    · by_cases hEqP : j = jp
      · subst hEqP; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd hSzJ hSlotB hx (hPEq ▸ hh)
      · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp hEqP hnd hndP hxIn (by rw [hPSz]; omega)
          (by dsimp only [fData] at hh; rw [← hPEq]; unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    · by_cases hEqP : j = jp
      · subst hEqP
        have ⟨_, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
        have hMktNe : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr mkt) ≠ mktB := by
          rw [hMEq, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1]; exact hNoMktB _ (List.getElem_mem hjm)
        have hSlNe : slotIdx.toNat ≠ slotB := fun h => by
          have hEqU : slotIdx = UInt64.ofNat slotB := UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)])
          rw [hEqU, hPEq] at hMkEqPre; exact hMktNe (hMkEqPre.trans hMktS)
        exact pfl_prot_not_in_other_leg (progId := progId) hB hj hnd hSzJ hSlotB hLt8 hSlNe hx (hPEq ▸ hl)
      · have hLN := legPtrAt_toNat hPNW hLt8
        exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp hEqP hnd hndP hxIn (by rw [hPSz]; omega)
          (by dsimp only [fData] at hl; rw [← hPEq]; unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  apply pflLegOrClosePres_of_prot
  intro j hj hnd hkj x hx
  have hOwnJ : (c.acctOrEmpty (metas[j]'hj).key).owner = progId := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.1
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.2.1
  have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd hSzJ hSlotB hx
  have hNR12 := hProtNotR12 j hj hnd hkj x hx
  have hMidX := hMidAgreeSlot j hj hnd hOwnJ x hxIn hNR12
  by_cases hMode1 : (mode == 1) = true
  · simp only [hMode1, ↓reduceIte] at kPost
    obtain ⟨_, a1, ha1, k1⟩ := bind_ok_elim kPost; rw [(UserSecurity.require_ok_elim ha1).2] at k1
    obtain ⟨_, a2, ha2, k1⟩ := bind_ok_elim k1; have ⟨hn9B, ha2e⟩ := UserSecurity.require_ok_elim ha2; rw [ha2e] at k1
    have hn9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9B)
    obtain ⟨liqPfl, a3, ha3, k1⟩ := bind_ok_elim k1; have ha3e := UserSecurity.nextCursor_ok_pure ha3; subst a3
    obtain ⟨liqOwner, a4, ha4, k1⟩ := bind_ok_elim k1; have ha4e := UserSecurity.nextCursor_ok_pure ha4; subst a4
    obtain ⟨_, a5, ha5, k1⟩ := bind_ok_elim k1; have ⟨ndLPm, ha5e⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha5; rw [ha5e] at k1
    obtain ⟨_, a6, ha6, k1⟩ := bind_ok_elim k1; rw [(ChainOpSplSwaps.perc_requireNonDup_ok ha6).2] at k1
    obtain ⟨_, a7, ha7, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireSigner_ok_pure ha7).1] at k1
    obtain ⟨_, a8, ha8, k1⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure ha8] at k1
    obtain ⟨_, a9, ha9, k1⟩ := bind_ok_elim k1; have ⟨ha9e, _⟩ := ChainOpSplSwaps.requireKeyNe_ok ha9; rw [ha9e] at k1
    obtain ⟨_, a10, ha10, k1⟩ := bind_ok_elim k1; have ⟨ha10e, _, hLPLenM, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha10; rw [ha10e] at k1
    obtain ⟨_, a11, ha11, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure ha11).1] at k1
    obtain ⟨_, a12, ha12, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure ha12).1] at k1
    obtain ⟨_, a13, ha13, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha13).2] at k1
    obtain ⟨_, a14, ha14, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.require_ok_elim ha14).2] at k1
    have hTokHdrEq : ∀ y, inSpanNat tokP 88 y → sMid.mem y = sPre.mem y := fun y hy => by
      have hNRy := hNotR12Hdr tokP hRT ndT y hy
      rcases hMidCase with hA | ⟨_, _, hB'⟩
      · exact hA y (by unfold inSpanNat at hy; omega) hNRy
      · have hDTV := (hWf n dex ixS pid h0).2 tokP vp hRT hRV ndT ndV (cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR6 hCR5)
        have hDTLT := (hWf n dex ixS pid h0).2 tokP liqTok hRT hRLT ndT ndLT (cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR6 hCR3)
        have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
        exact hB' y (by unfold inSpanNat at hy; omega) hNRy
          (fun h => by unfold inSpanNat at hy h; rcases hDTV.2 with d | d <;> omega)
          (fun h => by unfold inSpanNat at hy h; rcases hDTLT.2 with d | d <;> omega)
    have hNCPre : AccountView.nextCursor tokP sPre = .ok liqPfl sPre := by
      have hDupEq : sMid.mem tokP = sPre.mem tokP := hTokHdrEq tokP ⟨Nat.le_refl _, by omega⟩
      have h80 := u64_add_nw (a := tokP) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hLenEq : sMid.readU64 (tokP + ABI.accDataLenOffset) = sPre.readU64 (tokP + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun y hy =>
          hTokHdrEq y (by unfold inSpan at hy; rw [h80] at hy; unfold inSpanNat; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hCondM : (sMid.readU8 tokP == ABI.nonDupMarker) = true := by change (sMid.mem tokP == ABI.nonDupMarker) = true; rw [hDupEq, ndT]; rfl
      have hCondP : (sPre.readU8 tokP == ABI.nonDupMarker) = true := by change (sPre.mem tokP == ABI.nonDupMarker) = true; rw [ndT]; rfl
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at ha3 ⊢
      simp only [Bind.bind, SolanaM.bind, Pure.pure, hCondM, hCondP, ↓reduceIte, hLenEq] at ha3 ⊢; cases ha3; rfl
    have hCR7 : UserSecurity.CursorReachableN dex sPre 7 liqPfl := .next hCR6 hNCPre
    have hRLP : UserSecurity.AccInTx n dex sPre liqPfl := ⟨7, by omega, hCR7⟩
    obtain ⟨jlp, hjlp, hLPEq, _, _⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 hRLP
    have hLPLoPre : ACC_MEM_LO.toNat ≤ liqPfl.toNat := by
      have hOffLe : ∀ (specs : List SerializedAccSpec) (k : Nat), k < specs.length → accOffsetNat specs k ≤ totalAccsBytes specs := by
        intro specs; induction specs with
        | nil => intro _ h; cases h
        | cons _ rest ih => intro k hk; cases k with | zero => exact Nat.zero_le _ | succ k' => exact Nat.add_le_add_left (ih k' (Nat.lt_of_succ_lt_succ hk)) _
      have hLe := hOffLe (txAccSpecs c metas signers) jlp (by rw [txAccSpecs_length]; exact hjlp)
      have hNoW := hB.2.2; rw [hLPEq]; unfold accPtr
      have h1 := u64_add_nw (a := ACC_MEM_LO) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
      have h2 := u64_add_ofNat_toNat_noWrap (a := ACC_MEM_LO + 8) (k := accOffsetNat (txAccSpecs c metas signers) jlp) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; omega)
      omega
    have hndLP : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false := by
      cases hDupT : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup with
      | false => rfl
      | true =>
        exfalso
        have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
        have hS7 := hv.slotsValid jlp (by rw [txAccSpecs_length]; exact hjlp); unfold ValidAccSlot at hS7; simp only [hDupT, ↓reduceIte] at hS7
        have hNotInOther : ∀ k (hk : k < metas.length), jlp ≠ k →
            ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
            ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (88 + (c.acctOrEmpty (metas[k]'hk).key).data.size + 10240) liqPfl := fun k hk hne hndK hIn => by
          have hD := hv.slots_disjoint (i := jlp) (j := k) (by rw [txAccSpecs_length]; exact hjlp) (by rw [txAccSpecs_length]; exact hk) hne
          have hSk := hv.slotsValid k (by rw [txAccSpecs_length]; exact hk); unfold ValidAccSlot at hSk; simp only [hndK, Bool.false_eq_true, ↓reduceIte] at hSk
          have hBndK := accStride_bounds _ hSk.2.2.2.2.2.2.2.2
          have hIk := serializeTx_slot_info c metas signers ix progId hB hk hndK
          have hSzEq : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).dataLen.toNat = (c.acctOrEmpty (metas[k]'hk).key).data.size := by
            have hEq := congrArg UInt64.toNat (hSk.2.2.2.2.2.2.2.1.symm.trans hIk.2.2.2.2.2.2.1)
            have hSm := hB.2.1 (metas[k]'hk) (List.getElem_mem hk)
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hEq; exact hEq
          have hStrK : 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size + 10240 ≤ ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).stride.toNat := by
            unfold SerializedAccSpec.stride; simp only [hndK, Bool.false_eq_true, ↓reduceIte]; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          have hStr7 : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).stride.toNat = 8 := by unfold SerializedAccSpec.stride; simp [hDupT]
          rw [hLPEq] at hIn; unfold inSpanNat at hIn; rcases hD with d | d <;> omega
        have hNeIdx : ∀ m a jm', m < n.toNat → UserSecurity.CursorReachableN dex sPre m a →
            a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm' → m ≠ 7 → jlp ≠ jm' := fun m a jm' hm hR hEq hm7 hEqJ => by
          subst hEqJ; exact cursorReachable_ptr_ne hB h0 hm (by omega) hm7 hR hCR7 (hEq.trans hLPEq.symm)
        have hNRlp : ¬ R12 liqPfl := by
          have hNe0 := hNotInOther jd hjd (hNeIdx 0 dex jd (by omega) hCR0 hDEq (by decide)) hndD
          have hNe1 := hNotInOther jm hjm (hNeIdx 1 mkt jm (by omega) hCR1 hMEq (by decide)) hndM
          have hNe2 := hNotInOther jp hjp (hNeIdx 2 pfl jp (by omega) hCR2 hPEq (by decide)) hndP
          rintro (hd | hm | hh | hl)
          · exact hNe0 (by rw [← hDEq, hDSz]; unfold inSpanNat at hd ⊢; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hd; omega)
          · exact hNe1 (by rw [← hMEq, hMSz]; unfold inSpanNat at hm ⊢; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hm; omega)
          · exact hNe2 (by rw [← hPEq, hPSz]; unfold inPflHdr4 at hh; unfold inSpanNat; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hh; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
          · have hLN := legPtrAt_toNat hPNW hLt8
            exact hNe2 (by rw [← hPEq, hPSz]; unfold inSpanNat at hl ⊢; rw [hLN, ChainOpSplSwaps.dataPtr_toNat (by omega)] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
        have hMidEqLp : sMid.mem liqPfl = sPre.mem liqPfl := by
          rcases hMidCase with hA | ⟨_, _, hB'⟩
          · exact hA liqPfl hLPLoPre hNRlp
          · have hNeV := hNotInOther jv hjv (hNeIdx 5 vp jv (by omega) hCR5 hVEq (by decide)) hndV
            have hNeLT := hNotInOther jlt hjlt (hNeIdx 3 liqTok jlt (by omega) hCR3 hLTEq (by decide)) hndLT
            exact hB' liqPfl hLPLoPre hNRlp
              (fun h => hNeV ⟨by rw [← hVEq]; exact h.1, Nat.lt_of_lt_of_le (hVEq ▸ h.2) (Nat.add_le_add_left (by omega) _)⟩)
              (fun h => hNeLT ⟨by rw [← hLTEq]; exact h.1, Nat.lt_of_lt_of_le (hLTEq ▸ h.2) (Nat.add_le_add_left (by omega) _)⟩)
        have hDupLt : sPre.mem liqPfl ≠ ABI.nonDupMarker := by
          change sPre.readU8 liqPfl ≠ ABI.nonDupMarker
          rw [hLPEq, hS7.1]; exact hS7.2
        exact hDupLt (hMidEqLp.symm.trans ndLPm)
    have hIlp := serializeTx_slot_info c metas signers ix progId hB hjlp hndLP
    have hLPLenPre : sPre.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
      have h80 := u64_add_nw (a := liqPfl) (b := ABI.accDataLenOffset) (by rw [hLPEq]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hIlp.2.1; omega)
      have hEq : sMid.readU64 (liqPfl + ABI.accDataLenOffset) = sPre.readU64 (liqPfl + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [h80, hLPEq]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hIlp.2.1; omega) fun y hy => by
          have hyIn : inSpanNat liqPfl 88 y := by unfold inSpan at hy; rw [h80] at hy; unfold inSpanNat; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
          have hNRy := hNotR12Hdr liqPfl hRLP (by rw [hLPEq]; exact hIlp.2.2.1) y hyIn
          rcases hMidCase with hA | ⟨_, _, hB'⟩
          · exact hA y (by unfold inSpanNat at hyIn; omega) hNRy
          · have hDTV := (hWf n dex ixS pid h0).2 liqPfl vp hRLP hRV (by rw [hLPEq]; exact hIlp.2.2.1) ndV (cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR7 hCR5)
            have hDTLT := (hWf n dex ixS pid h0).2 liqPfl liqTok hRLP hRLT (by rw [hLPEq]; exact hIlp.2.2.1) ndLT (cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR7 hCR3)
            have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            exact hB' y (by unfold inSpanNat at hyIn; omega) hNRy
              (fun h => by unfold inSpanNat at hyIn h; rcases hDTV.2 with d | d <;> omega)
              (fun h => by unfold inSpanNat at hyIn h; rcases hDTLT.2 with d | d <;> omega)
      exact hEq.symm.trans hLPLenM
    have hLPSz := slot_size_of_readU64 hB hjlp hndLP (hLPEq ▸ hLPLenPre)
    have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [hLPEq, dataPtr_toNat_of_lt (by have := hIlp.2.1; omega), ← hLPSz]; have := hIlp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    obtain ⟨liqSlot, a15, ha15, k1⟩ := bind_ok_elim k1
    by_cases hEqLP : j = jlp
    · subst hEqLP
      have hSlU : (UInt64.ofNat slotB).toNat < MAX_LEGS.toNat := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]; exact hSlotB
      have ⟨hActS, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
      have hAllLegMid : ∀ y, inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) (UInt64.ofNat slotB)) PflOff.legStride.toNat y → sMid.mem y = sPre.mem y := fun y hy => by
        have hyP : InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB y := Or.inr (Or.inr (Or.inr (hLPEq ▸ hy)))
        exact hMidAgreeSlot j hj hnd hOwnJ y (pfl_prot_in_slot (progId := progId) hB hj hnd hSzJ hSlotB hyP).2 (hProtNotR12 j hj hnd hkj y hyP)
      have hActM : sMid.readU8 (Program.legPtrAt (AccountView.dataPtr liqPfl) (UInt64.ofNat slotB) + LegOff.active) ≠ 0 := by
        change sMid.mem _ ≠ 0
        rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0,
            hAllLegMid _ ⟨Nat.le_refl _, by have : PflOff.legStride.toNat = 104 := rfl; omega⟩]
        change sPre.mem _ ≠ 0 at hActS; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActS; rw [hLPEq]; exact hActS
      have hMktKMid : ∀ y, inSpanNat (AccountView.keyPtr mkt) 32 y → sMid.mem y = sPre.mem y := fun y hy => by
        have hK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
        have hy88 : inSpanNat mkt 88 y := by unfold inSpanNat at hy ⊢; rw [hK] at hy; omega
        have hNRy := hNotR12Hdr mkt hRM ndM y hy88
        rcases hMidCase with hA | ⟨_, _, hB'⟩
        · exact hA y (by unfold inSpanNat at hy88; omega) hNRy
        · have hNeMV : jm ≠ jv := fun h => by subst h; exact cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR1 hCR5 (hMEq.trans hVEq.symm)
          have hNeMLT : jm ≠ jlt := fun h => by subst h; exact cursorReachable_ptr_ne hB h0 (by omega) (by omega) (by decide) hCR1 hCR3 (hMEq.trans hLTEq.symm)
          have hNV := not_in_other_slot_full (progId := progId) (szJ := 253) hB hjm hjv hNeMV hndM hndV ⟨by rw [← hMEq]; exact hy88.1, by rw [← hMEq]; have := hy88.2; omega⟩ (by omega)
          have hNLT := not_in_other_slot_full (progId := progId) (szJ := 253) hB hjm hjlt hNeMLT hndM hndLT ⟨by rw [← hMEq]; exact hy88.1, by rw [← hMEq]; have := hy88.2; omega⟩ (by omega)
          exact hB' y (by unfold inSpanNat at hy88; omega) hNRy (hVEq ▸ hNV) (hLTEq ▸ hNLT)
      have hMkNeM : LeanSVM.Verify.readPubkey sMid (Program.legPtrAt (AccountView.dataPtr liqPfl) (UInt64.ofNat slotB) + LegOff.market) ≠
          LeanSVM.Verify.readPubkey sMid (AccountView.keyPtr mkt) := by
        have hLN := legPtrAt_toNat hLPNW hSlU; have hLHi := legPtrAt_nw hLPNW hSlU
        have hOff := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr liqPfl) (UInt64.ofNat slotB)) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
        have h1' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := sPre)
          (by rw [hOff, hLN, hLPEq, dataPtr_toNat_of_lt (by have := hIlp.2.1; omega)]; unfold legByteOff; have := hIlp.1; omega)
          (by rw [hOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
          fun y _ hy => hAllLegMid y ⟨by unfold inSpanNat at hy; rw [hOff] at hy; omega, by unfold inSpanNat at hy; rw [hOff] at hy; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega⟩
        have hK := ChainOpSplSwaps.keyPtr_toNat (a := mkt) (by omega)
        have h2' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sMid) (s2 := sPre) (by rw [hK]; omega) (by rw [hK]; omega) fun y _ hy => hMktKMid y hy
        rw [h1', h2', hLPEq, hMktS, hMEq, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1]
        exact Ne.symm (hNoMktB _ (List.getElem_mem hjm))
      have ⟨hLSl, hLNeU, hSp15, hM15⟩ := findOrAllocLegSlot_other_leg hLPNW hSlU hSpMHi hActM hMkNeM ha15
      have hLNe : liqSlot.toNat ≠ slotB := fun h =>
        hLNeU (UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]))
      let R12M1 : UInt64 → Prop := fun y =>
        R12 y ∨ inPflHdr4 (AccountView.dataPtr liqPfl) y ∨ inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat y
      have ⟨_, _, _, _, hMPost⟩ := (cfs_op12_mode1_after_alloc (R := R12M1) hDNW hMNW hPNW hLPNW hLt8 hLSl
        (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h)))
        (fun _ h => Or.inl (Or.inr (Or.inr (Or.inl h)))) (fun _ h => Or.inl (Or.inr (Or.inr (Or.inr h))))
        (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))).2 a15 () sPost (by rw [hSp15]; omega) (by rw [hSp15]; omega) k1
      have hNotLH : ¬ inPflHdr4 (AccountView.dataPtr liqPfl) x := fun hh => pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd hSzJ hSlotB hx (hLPEq ▸ hh)
      have hNotLL : ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat x := fun hl =>
        pfl_prot_not_in_other_leg (progId := progId) hB hj hnd hSzJ hSlotB hLSl hLNe hx (hLPEq ▸ hl)
      have hNR12M1 : ¬ R12M1 x := by rintro (h | h | h); exact hNR12 h; exact hNotLH h; exact hNotLL h
      exact ((hMPost x hxLo hNR12M1).trans (hM15 x hxLo hNotLH hNotLL)).trans hMidX
    · have hLSl := ChainOpSplSwaps.findOrAllocLegSlot_lt_max ha15
      let R12M1 : UInt64 → Prop := fun y => R12 y ∨ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat y
      have ⟨_, _, hLe15, hDr15, hM15⟩ := (cfs_findOrAllocLegSlot_in (R := R12M1) hLPNW (fun _ h => Or.inr h)).2 sMid liqSlot a15 (Nat.zero_le _) hSpMHi ha15
      have ⟨_, _, _, _, hMPost⟩ := (cfs_op12_mode1_after_alloc (R := R12M1) hDNW hMNW hPNW hLPNW hLt8 hLSl
        (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h)))
        (fun _ h => Or.inl (Or.inr (Or.inr (Or.inl h)))) (fun _ h => Or.inl (Or.inr (Or.inr (Or.inr h))))
        (fun _ hh => Or.inr (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega))
        (fun _ hl => Or.inr (by have hN := legPtrAt_toNat hLPNW hLSl; unfold inSpanNat at hl ⊢; rw [hN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega))).2
        a15 () sPost (by omega) (by omega) k1
      have hNotLP : ¬ inSpanNat (AccountView.dataPtr liqPfl) PflOff.size.toNat x :=
        fun h => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjlp hEqLP hnd hndLP hxIn (by rw [hLPSz]; omega) (hLPEq ▸ h)
      have hNR12M1 : ¬ R12M1 x := fun h => h.elim hNR12 hNotLP
      exact ((hMPost x hxLo hNR12M1).trans (hM15 x hxLo hNR12M1)).trans hMidX
  · simp only [hMode1, Bool.false_eq_true, ↓reduceIte] at kPost
    have ⟨_, _, _, _, hMPost⟩ := (cfs_op12_mode0 (R := R12) hMNW hPNW hLt8
      (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))).2
      sMid () sPost (by omega) hSpMHi kPost
    exact (hMPost x hxLo hNR12).trans hMidX

/-! ### Op 23 (`handleTradeWithMatcher`) P1 Other-Leg Isolation under ANY `CpiPolicy` Matcher -/

private theorem op23_validateMatcherHeader_pure {mcData reqSeq : Ptr} {s s' : SvmState}
    (h : Program.validateMatcherHeader mcData reqSeq s = .ok () s') : s' = s := by
  unfold Program.validateMatcherHeader at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU32_ok_pure h1).2] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU32_ok_pure h2).2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h3).2] at h
  exact (UserSecurity.require_ok_elim h).2

private theorem op23_validateMatcherLeg_pure {legPtr maxQty limitPrice : Ptr} {takerIsBuying : UInt8}
    {s s' : SvmState} {r : UInt64 × UInt64}
    (h : Program.validateMatcherLeg legPtr maxQty limitPrice takerIsBuying s = .ok r s') : s' = s := by
  unfold Program.validateMatcherLeg at h
  obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at h
  obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h2).2] at h
  obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim h3).2] at h
  by_cases hl : (limitPrice != 0) = true
  · simp only [hl, ↓reduceIte] at h
    by_cases hb : (takerIsBuying != 0) = true
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim h4).2] at h; cases h; rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, s4, h4, h⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim h4).2] at h; cases h; rfl
  · simp only [hl, Bool.false_eq_true, ↓reduceIte] at h; cases h; rfl

private theorem op23_checkDistinctMarketIdLoop_pure :
    ∀ (rem : Nat) (mktArr mid j cnt : UInt64) (s s' : SvmState),
      cnt.toNat - j.toNat ≤ rem → Program.checkDistinctMarketIdLoop mktArr mid j cnt s = .ok () s' → s' = s
  | 0, _, _, _, _, _, _, hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h; split at h
    · next hlt => have := UInt64.lt_iff_toNat_lt.mp hlt; omega
    · cases h; rfl
  | rem + 1, mktArr, mid, j, cnt, s, s', hle, h => by
    unfold Program.checkDistinctMarketIdLoop at h; split at h
    · next hlt =>
      have hltN := UInt64.lt_iff_toNat_lt.mp hlt
      obtain ⟨_, s1, h1, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h1).2] at h
      obtain ⟨_, s2, h2, h⟩ := bind_ok_elim h; rw [(UserSecurity.loadU64_ok_pure h2).2] at h
      obtain ⟨_, s3, h3, h⟩ := bind_ok_elim h; rw [(UserSecurity.require_ok_elim h3).2] at h
      have hj1 : (j + 1).toNat = j.toNat + 1 := u64_add_nw (by have := cnt.toNat_lt; have : (1 : UInt64).toNat = 1 := rfl; omega)
      exact op23_checkDistinctMarketIdLoop_pure rem mktArr mid (j + 1) cnt s s' (by omega) h
    · cases h; rfl

private theorem op23_prep_loop_mem
    {s0 : SvmState} {n : UInt64} {dex ctxBuf reqBuf mktArr k : Ptr}
    (hAllLo : ∀ a, UserSecurity.AccInTx n dex s0 a → ACC_MEM_LO.toNat ≤ a.toNat)
    (hWf0 : ∀ a, UserSecurity.AccInTx n dex s0 a → s0.mem a = ABI.nonDupMarker →
      ACC_MEM_LO.toNat ≤ a.toNat ∧ a.toNat + 88 + (s0.readU64 (a + ABI.accDataLenOffset)).toNat + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hkLe : k.toNat ≤ MAX_LEGS.toNat) (hn6k : 6 + k.toNat ≤ n.toNat)
    (hCtxReq : ctxBuf.toNat + 56 ≤ reqBuf.toNat)
    (hReqMkt : reqBuf.toNat + 416 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem) (hiLe : i.toNat ≤ k.toNat)
    (curMkt afterMkts : AccountView) (s s' : SvmState)
    (hAccEq : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s.mem x = s0.mem x)
    (hReach : UserSecurity.CursorReachableN dex s0 (6 + i.toNat) curMkt)
    (hCtx24 : s.readU64 (ctxBuf + 24) = mktArr) (hCtx32 : s.readU64 (ctxBuf + 32) = reqBuf)
    (hCtx40 : s.readU64 (ctxBuf + 40) = k)
    (hCall : Program.prepMatcherOffersLoop curMkt ctxBuf i s = .ok afterMkts s') :
    ∃ mkts : List AccountView,
      mkts.length = k.toNat - i.toNat ∧ s'.cpiHandler = s.cpiHandler ∧ s'.stackSp = s.stackSp ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat ctxBuf 56 x → s'.mem x = s.mem x) ∧
      s'.mem reqBuf = s.mem reqBuf ∧
      UserSecurity.CursorReachableN dex s0 (6 + k.toNat) afterMkts ∧
      (∀ l, l < i.toNat → s'.readU64 (mktArr + UInt64.ofNat l * 8) = s.readU64 (mktArr + UInt64.ofNat l * 8)) ∧
      (∀ (l : Nat) (hl : l < mkts.length), s'.readU64 (mktArr + UInt64.ofNat (i.toNat + l) * 8) = mkts[l]'hl) ∧
      (∀ m ∈ mkts, (∃ st, 6 ≤ st ∧ st < n.toNat ∧ UserSecurity.CursorReachableN dex s0 st m) ∧ s0.mem m = ABI.nonDupMarker ∧
        s0.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧ s0.readU32 (AccountView.dataPtr m) = MAGIC_MARKET) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  induction rem generalizing i curMkt s with
  | zero =>
    have hge : ¬ (i < MAX_LEGS) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    unfold Program.prepMatcherOffersLoop at hCall; simp only [hge, ↓reduceDIte] at hCall; cases hCall
    have hik : i.toNat = k.toNat := by have : MAX_LEGS.toNat = 8 := rfl; omega
    exact ⟨[], by simp; omega, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, hik ▸ hReach, fun _ _ => rfl,
      (fun _ hl => by cases hl), (fun _ hm => by cases hm)⟩
  | succ r ih =>
    have hlt8 : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold Program.prepMatcherOffersLoop at hCall; simp only [hlt8, ↓reduceDIte] at hCall
    obtain ⟨kL, s1, h1, k1⟩ := bind_ok_elim hCall; have ⟨hkL, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k1
    rw [hCtx40] at hkL; rw [hkL] at k1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte] at k1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha1).2] at ka1
      obtain ⟨_, a2, ha2, ka2⟩ := bind_ok_elim ka1; rw [(UserSecurity.loadU64_ok_pure ha2).2] at ka2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [(UserSecurity.loadU64_ok_pure ha3).2] at ka3
      obtain ⟨maL, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨hmaL, hsa4⟩ := UserSecurity.loadU64_ok_pure ha4; rw [hsa4] at ka4; rw [hCtx24] at hmaL; rw [hmaL] at ka4
      obtain ⟨rbL, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hrbL, hsa5⟩ := UserSecurity.loadU64_ok_pure ha5; rw [hsa5] at ka5; rw [hCtx32] at hrbL; rw [hrbL] at ka5
      obtain ⟨bNd, a6, ha6, ka6⟩ := bind_ok_elim ka5; have ⟨hbNd, hsa6⟩ : bNd = s.mem curMkt ∧ a6 = s := by unfold rawLoadU8 at ha6; cases ha6; exact ⟨rfl, rfl⟩
      rw [hsa6] at ka6
      obtain ⟨_, a7, ha7, ka7⟩ := bind_ok_elim ka6; have ⟨hndB, hsa7⟩ := UserSecurity.require_ok_elim ha7; rw [hsa7] at ka7
      have hndS : s.mem curMkt = ABI.nonDupMarker := by rw [← hbNd]; exact beq_iff_eq.mp hndB
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; rw [UserSecurity.requireWritable_ok_pure ha8] at ka8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; have ⟨hsa9, _, hMLenS, hMMagS⟩ := UserSecurity.checkOwnedMagic_ok_pure ha9; rw [hsa9] at ka9
      obtain ⟨_, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [(UserSecurity.requireKeyEq_ok_pure ha10).1] at ka10
      obtain ⟨mid, a14, ha14, ka14⟩ := bind_ok_elim ka10; rw [(UserSecurity.loadU64_ok_pure ha14).2] at ka14
      obtain ⟨_, a15, ha15, ka15⟩ := bind_ok_elim ka14
      rw [op23_checkDistinctMarketIdLoop_pure i.toNat _ _ _ _ _ _ (by omega) ha15] at ka15
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka15
      have hB1Eq : b1 = s.writeU64 (mktArr + i * 8) curMkt := by unfold storeU64 rawStoreU64 at hb1; cases hb1; rfl
      have hi8 : (i * 8).toNat = i.toNat * 8 := by rw [UInt64.toNat_mul, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
      have hMktI : (mktArr + i * 8).toNat = mktArr.toNat + i.toNat * 8 := by rw [u64_add_nw (by rw [hi8]; have : MAX_LEGS.toNat = 8 := rfl; omega), hi8]
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [(UserSecurity.loadU8_ok_pure hb2).2] at kb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; rw [(UserSecurity.loadU8_ok_pure hb3).2] at kb3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; rw [(UserSecurity.loadU64_ok_pure hb4).2] at kb4
      obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; rw [(UserSecurity.loadU64_ok_pure hb5).2] at kb5
      obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5; rw [(UserSecurity.require_ok_elim hb6).2] at kb6
      obtain ⟨_, b7, hb7, kb7⟩ := bind_ok_elim kb6; rw [(UserSecurity.loadU64_ok_pure hb7).2] at kb7
      obtain ⟨_, b8, hb8, kb8⟩ := bind_ok_elim kb7; rw [(UserSecurity.loadU64_ok_pure hb8).2] at kb8
      obtain ⟨_, b9, hb9, kb9⟩ := bind_ok_elim kb8; rw [(UserSecurity.loadU64_ok_pure hb9).2] at kb9
      obtain ⟨_, b10, hb10, kb10⟩ := bind_ok_elim kb9; rw [(UserSecurity.loadU64_ok_pure hb10).2] at kb10
      let rOff := reqBuf + 32 + i * 48
      have hi48 : (i * 48).toNat = i.toNat * 48 := by rw [UInt64.toNat_mul, show (48 : UInt64).toNat = 48 from rfl, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
      have hR32 : (reqBuf + 32).toNat = reqBuf.toNat + 32 := u64_add_nw (by have : (32 : UInt64).toNat = 32 := rfl; omega)
      have hROffN : rOff.toNat = reqBuf.toNat + 32 + i.toNat * 48 := by dsimp only [rOff]; rw [u64_add_nw (by rw [hR32, hi48]; have : MAX_LEGS.toNat = 8 := rfl; omega), hR32, hi48]
      have hW8 : ∀ (off : UInt64) (v : UInt8) (u1 u2 : SvmState), off.toNat < 48 → storeU8 rOff off v u1 = .ok () u2 →
          u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧
          (∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → u2.mem x = u1.mem x) := fun off v u1 u2 ho hu => by
        unfold storeU8 rawStoreU8 at hu; cases hu
        have hbo := u64_add_nw (a := rOff) (b := off) (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega)⟩
      have hW64 : ∀ (off v : UInt64) (u1 u2 : SvmState), off.toNat + 8 ≤ 48 → storeU64 rOff off v u1 = .ok () u2 →
          u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧
          (∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → u2.mem x = u1.mem x) := fun off v u1 u2 ho hu => by
        unfold storeU64 rawStoreU64 at hu; cases hu
        have hbo := u64_add_nw (a := rOff) (b := off) (by have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact ⟨rfl, rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨h1, h2⟩ => by omega)⟩
      obtain ⟨_, c1, hc1, kc1⟩ := bind_ok_elim kb10; have ⟨cp1, sp1, m1⟩ := hW8 0 _ _ _ (by decide) hc1
      obtain ⟨_, c2, hc2, kc2⟩ := bind_ok_elim kc1; have ⟨cp2, sp2, m2⟩ := hW8 1 _ _ _ (by decide) hc2
      obtain ⟨_, c3, hc3, kc3⟩ := bind_ok_elim kc2; have ⟨cp3, sp3, m3⟩ := hW8 2 _ _ _ (by decide) hc3
      obtain ⟨_, c4, hc4, kc4⟩ := bind_ok_elim kc3; have ⟨cp4, sp4, m4⟩ := hW64 8 _ _ _ (by decide) hc4
      obtain ⟨_, c5, hc5, kc5⟩ := bind_ok_elim kc4; have ⟨cp5, sp5, m5⟩ := hW64 16 _ _ _ (by decide) hc5
      obtain ⟨_, c6, hc6, kc6⟩ := bind_ok_elim kc5; have ⟨cp6, sp6, m6⟩ := hW64 24 _ _ _ (by decide) hc6
      obtain ⟨_, c7, hc7, kc7⟩ := bind_ok_elim kc6; rw [(UserSecurity.loadU64_ok_pure hc7).2] at kc7
      obtain ⟨_, c8, hc8, kc8⟩ := bind_ok_elim kc7; have ⟨cp8, sp8, m8⟩ := hW64 32 _ _ _ (by decide) hc8
      obtain ⟨_, c9, hc9, kc9⟩ := bind_ok_elim kc8; rw [(UserSecurity.loadU64_ok_pure hc9).2] at kc9
      obtain ⟨_, c10, hc10, kc10⟩ := bind_ok_elim kc9; have ⟨cp10, sp10, m10⟩ := hW64 40 _ _ _ (by decide) hc10
      obtain ⟨nxt, c11, hc11, kc11⟩ := bind_ok_elim kc10; have hc11Eq := UserSecurity.nextCursor_ok_pure hc11; rw [hc11Eq] at hc11 kc11
      have hM10 : ∀ x, (x.toNat < rOff.toNat ∨ rOff.toNat + 48 ≤ x.toNat) → c10.mem x = b1.mem x := fun x hx =>
        (m10 x hx).trans ((m8 x hx).trans ((m6 x hx).trans ((m5 x hx).trans ((m4 x hx).trans ((m3 x hx).trans ((m2 x hx).trans (m1 x hx)))))))
      have hCpi10 : c10.cpiHandler = s.cpiHandler := by rw [cp10, cp8, cp6, cp5, cp4, cp3, cp2, cp1, hB1Eq]; rfl
      have hSp10 : c10.stackSp = s.stackSp := by rw [sp10, sp8, sp6, sp5, sp4, sp3, sp2, sp1, hB1Eq]; rfl
      have hStepAcc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → c10.mem x = s.mem x := fun x hx =>
        (hM10 x (Or.inr (by have : MAX_LEGS.toNat = 8 := rfl; omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨_, h2⟩ => by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hStepCtx : ∀ x, inSpanNat ctxBuf 56 x → c10.mem x = s.mem x := fun x hx =>
        (hM10 x (Or.inl (by unfold inSpanNat at hx; omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨h1, _⟩ => by unfold inSpanNat at hx; omega)
      have hCtxRd : ∀ off : UInt64, off.toNat + 8 ≤ 56 → c10.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off hO => by
        have hbo := u64_add_nw (a := ctxBuf) (b := off) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hStepCtx x (by unfold inSpan at hx; unfold inSpanNat; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hCurIn : UserSecurity.AccInTx n dex s0 curMkt := ⟨6 + i.toNat, by omega, hReach⟩
      have hCurLo := hAllLo curMkt hCurIn
      have hnd0 : s0.mem curMkt = ABI.nonDupMarker := (hAccEq curMkt hCurLo).symm.trans hndS
      have ⟨_, hCurHi⟩ := hWf0 curMkt hCurIn hnd0
      have h80 := u64_add_nw (a := curMkt) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
      have hCurLen0 : s0.readU64 (curMkt + ABI.accDataLenOffset) = MktOff.size :=
        (readU64_eq_of_memEqRange (s1 := s) (s2 := s0) (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
          fun x hx => hAccEq x (by unfold inSpan at hx; rw [h80] at hx; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)).symm.trans hMLenS
      have hCurDp := ChainOpSplSwaps.dataPtr_toNat (a := curMkt) (by omega)
      have hCurMag0 : s0.readU32 (AccountView.dataPtr curMkt) = MAGIC_MARKET :=
        (readU32_eq_of_memEqRange (s1 := s) (s2 := s0) (by rw [hCurDp]; rw [hCurLen0] at hCurHi; have : MktOff.size.toNat = 416 := rfl; omega)
          fun x hx => hAccEq x (by unfold inSpan at hx; rw [hCurDp] at hx; omega)).symm.trans hMMagS
      have hNC0 : AccountView.nextCursor curMkt s0 = .ok nxt s0 := by
        have hDup10 : c10.mem curMkt = ABI.nonDupMarker := (hStepAcc curMkt hCurLo).trans hndS
        have hLen10 : c10.readU64 (curMkt + ABI.accDataLenOffset) = s0.readU64 (curMkt + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx =>
            (hStepAcc x (by unfold inSpan at hx; rw [h80] at hx; omega)).trans (hAccEq x (by unfold inSpan at hx; rw [h80] at hx; omega))
        have hCondC : (c10.readU8 curMkt == ABI.nonDupMarker) = true := by change (c10.mem curMkt == ABI.nonDupMarker) = true; rw [hDup10]; rfl
        have hCond0 : (s0.readU8 curMkt == ABI.nonDupMarker) = true := by change (s0.mem curMkt == ABI.nonDupMarker) = true; rw [hnd0]; rfl
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hc11 ⊢
        simp only [Bind.bind, SolanaM.bind, Pure.pure, hCondC, hCond0, ↓reduceIte, hLen10] at hc11 ⊢; cases hc11; rfl
      have h1N : (i + 1).toNat = i.toNat + 1 := u64_add_nw (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hStepReq : c10.mem reqBuf = s.mem reqBuf :=
        (hM10 reqBuf (Or.inl (by omega))).trans <| by
          rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ reqBuf _ (by have : MAX_LEGS.toNat = 8 := rfl; omega) (fun ⟨h1, _⟩ => by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hReachNxt : UserSecurity.CursorReachableN dex s0 (6 + (i + 1).toNat) nxt := by
        rw [h1N, show 6 + (i.toNat + 1) = (6 + i.toNat) + 1 by omega]; exact .next hReach hNC0
      obtain ⟨rest, hRLen, hRCpi, hRSp, hRAcc, hRCtx, hRReq, hRAfter, hROld, hRNew, hRMem⟩ :=
        ih (i + 1) (by omega) (by omega) nxt c10 (fun x hx => (hStepAcc x hx).trans (hAccEq x hx)) hReachNxt
          ((hCtxRd 24 (by decide)).trans hCtx24) ((hCtxRd 32 (by decide)).trans hCtx32) ((hCtxRd 40 (by decide)).trans hCtx40) kc11
      have hC10ReadI : c10.readU64 (mktArr + i * 8) = curMkt :=
        (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          hM10 x (Or.inr (by unfold inSpan at hx; have : MAX_LEGS.toNat = 8 := rfl; omega))).trans (by rw [hB1Eq]; exact SvmState.readU64_writeU64_same s (mktArr + i * 8) curMkt)
      have hC10ReadLt : ∀ l, l < i.toNat → c10.readU64 (mktArr + UInt64.ofNat l * 8) = s.readU64 (mktArr + UInt64.ofNat l * 8) := fun l hl => by
        have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          rw [UInt64.toNat_mul, hlN, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
        have hMl := u64_add_nw (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          (hM10 x (Or.inr (by unfold inSpan at hx; have : MAX_LEGS.toNat = 8 := rfl; omega))).trans <| by
            rw [hB1Eq]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by have : MAX_LEGS.toNat = 8 := rfl; omega)
              (fun ⟨h1, _⟩ => by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      refine ⟨curMkt :: rest, by simp only [List.length_cons, hRLen]; omega, hRCpi.trans hCpi10, hRSp.trans hSp10,
        fun x hx => (hRAcc x hx).trans (hStepAcc x hx), fun x hx => (hRCtx x hx).trans (hStepCtx x hx),
        hRReq.trans hStepReq, hRAfter,
        fun l hl => (hROld l (by omega)).trans (hC10ReadLt l hl), fun l hl => ?_, fun m hm => ?_⟩
      · cases l with
        | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero]
          have hEqI : UInt64.ofNat i.toNat = i := UInt64.ofNat_toNat
          have hStep := hROld i.toNat (by omega); rw [hEqI] at hStep ⊢; exact hStep.trans hC10ReadI
        | succ l' =>
          simp only [List.getElem_cons_succ]; rw [show i.toNat + (l' + 1) = (i + 1).toNat + l' by omega]
          exact hRNew l' (by simp only [List.length_cons] at hl; omega)
      · rcases List.mem_cons.mp hm with rfl | hInR
        · exact ⟨⟨6 + i.toNat, by omega, by omega, hReach⟩, hnd0, hCurLen0, hCurMag0⟩
        · exact hRMem m hInR
    · simp only [hik, ↓reduceIte] at k1; cases k1
      have hikEq : i.toNat = k.toNat := by have : ¬ (i.toNat < k.toNat) := fun h => hik (UInt64.lt_iff_toNat_lt.mpr h); omega
      exact ⟨[], by simp; omega, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, hikEq ▸ hReach, fun _ _ => rfl,
        (fun _ hl => by cases hl), (fun _ hm => by cases hm)⟩

/-- Helper: `ValidLayout2` swap (`fLData`, `fSData` symmetric). -/
private theorem validLayout2_swap {dData mData f1 f2 : Ptr}
    (hL : UserSecurity.ValidLayout2 dData mData f1 f2) :
    UserSecurity.ValidLayout2 dData mData f2 f1 :=
  hL.swap

/-- `Program.settleMatcherOffersLoop` other-leg & outside-account preservation across all `k ≤ 8` offers:
    - For ANY active leg `slotB` on `pData ∈ {takerData, lpData}` whose market is distinct from every `m ∈ mkts`,
      ALL 104 bytes of `leg[slotB]` AND `pData[0..4)` are 100% preserved!
    - For ANY address outside `{dData, takerData, lpData} ∪ mkts`, memory is 100% preserved! -/
private theorem op23_settle_loop_p1
    {dData takerData lpData ctxBuf mktArr argsBuf k : Ptr} {mkts : List AccountView}
    (_hDAcc : ACC_MEM_LO.toNat ≤ dData.toNat) (hTAcc : ACC_MEM_LO.toNat ≤ takerData.toNat) (hLAcc : ACC_MEM_LO.toNat ≤ lpData.toNat)
    (_hDNW : dData.toNat + DexOff.size.toNat < 2 ^ 64) (hTNW : takerData.toNat + PflOff.size.toNat < 2 ^ 64) (hLNW : lpData.toNat + PflOff.size.toNat < 2 ^ 64)
    (hMktsOk : ∀ m ∈ mkts,
      UserSecurity.ValidLayout2 dData (AccountView.dataPtr m) takerData lpData ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr m).toNat ∧ (AccountView.keyPtr m).toNat + 32 < 2 ^ 64 ∧
      (∀ x, inSpanNat (AccountView.keyPtr m) 32 x →
        ¬ inSpanNat dData DexOff.size.toNat x ∧ ¬ inSpanNat (AccountView.dataPtr m) MktOff.size.toNat x ∧
        ¬ inSpanNat takerData PflOff.size.toNat x ∧ ¬ inSpanNat lpData PflOff.size.toNat x ∧
        ∀ m' ∈ mkts, ¬ inSpanNat (AccountView.dataPtr m') MktOff.size.toNat x))
    (hkLe : k.toNat ≤ MAX_LEGS.toNat) (hLen : mkts.length = k.toNat)
    (hArgsCtx : argsBuf.toNat + 40 ≤ ctxBuf.toNat) (hCtxMkt : ctxBuf.toNat + 40 ≤ mktArr.toNat)
    (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (rem : Nat) (i : UInt64) (hrem : MAX_LEGS.toNat - i.toNat = rem)
    (s s' : SvmState)
    (hSpLo : rem * 3200 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ ctxBuf.toNat)
    (hCtx8 : s.readU64 (ctxBuf + 8) = mktArr) (hCtx24 : s.readU64 (ctxBuf + 24) = k)
    (hCtx32 : s.readU64 (ctxBuf + 32) = argsBuf)
    (hArr : ∀ (l : Nat) (hl : l < k.toNat), s.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl))
    (hCall : Program.settleMatcherOffersLoop dData takerData lpData ctxBuf i s = .ok () s') :
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat dData DexOff.size.toNat x → ¬ inSpanNat takerData PflOff.size.toNat x →
      ¬ inSpanNat lpData PflOff.size.toNat x → (∀ m ∈ mkts, ¬ inSpanNat (AccountView.dataPtr m) MktOff.size.toNat x) →
      s'.mem x = s.mem x) ∧
    (∀ (pData slotB : Ptr), (pData = takerData ∨ pData = lpData) → slotB.toNat < MAX_LEGS.toNat →
      s.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 →
      (∀ m ∈ mkts, LeanSVM.Verify.readPubkey s (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr m)) →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → s'.mem x = s.mem x) ∧
      (∀ x, inSpanNat pData 4 x → s'.mem x = s.mem x)) := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  induction rem generalizing i s with
  | zero =>
    have hge : ¬ (i < MAX_LEGS) := fun h => by have := UInt64.lt_iff_toNat_lt.mp h; omega
    unfold Program.settleMatcherOffersLoop at hCall; simp only [hge, ↓reduceDIte] at hCall; cases hCall
    exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
  | succ r ih =>
    have hlt8 : i < MAX_LEGS := UInt64.lt_iff_toNat_lt.mpr (by omega)
    unfold Program.settleMatcherOffersLoop at hCall; simp only [hlt8, ↓reduceDIte] at hCall
    obtain ⟨kL, s1, h1, k1⟩ := bind_ok_elim hCall; have ⟨hkL, hs1⟩ := UserSecurity.loadU64_ok_pure h1; rw [hs1] at k1
    rw [hCtx24] at hkL; rw [hkL] at k1
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte] at k1
      have hikN : i.toNat < k.toNat := UInt64.lt_iff_toNat_lt.mp hik
      obtain ⟨_, a1, ha1, ka1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha1).2] at ka1
      obtain ⟨maL, a2, ha2, ka2⟩ := bind_ok_elim ka1; have ⟨hmaL, hsa2⟩ := UserSecurity.loadU64_ok_pure ha2; rw [hsa2] at ka2; rw [hCtx8] at hmaL; rw [hmaL] at ka2
      obtain ⟨_, a3, ha3, ka3⟩ := bind_ok_elim ka2; rw [(UserSecurity.loadU64_ok_pure ha3).2] at ka3
      obtain ⟨abL, a4, ha4, ka4⟩ := bind_ok_elim ka3; have ⟨habL, hsa4⟩ := UserSecurity.loadU64_ok_pure ha4; rw [hsa4] at ka4; rw [hCtx32] at habL; rw [habL] at ka4
      obtain ⟨mkt, a5, ha5, ka5⟩ := bind_ok_elim ka4; have ⟨hmkt, hsa5⟩ := UserSecurity.loadU64_ok_pure ha5; rw [hsa5] at ka5
      have hMktIn : mkt ∈ mkts := by
        have hAi := hArr i.toNat hikN; rw [show UInt64.ofNat i.toNat = i from UInt64.ofNat_toNat] at hAi
        rw [hmkt, hAi]; exact List.getElem_mem ..
      have ⟨hL2Base, hMkKLo, hMkKHi, hMkKDisj⟩ := hMktsOk mkt hMktIn
      obtain ⟨mode, a6, ha6, ka6⟩ := bind_ok_elim ka5; rw [(UserSecurity.loadU8_ok_pure ha6).2] at ka6
      obtain ⟨tl, a7, ha7, ka7⟩ := bind_ok_elim ka6; rw [(UserSecurity.loadU8_ok_pure ha7).2] at ka7
      obtain ⟨_, a8, ha8, ka8⟩ := bind_ok_elim ka7; rw [(UserSecurity.loadU64_ok_pure ha8).2] at ka8
      obtain ⟨_, a9, ha9, ka9⟩ := bind_ok_elim ka8; rw [(UserSecurity.loadU64_ok_pure ha9).2] at ka9
      obtain ⟨⟨ep, fq⟩, a10, ha10, ka10⟩ := bind_ok_elim ka9; rw [op23_validateMatcherLeg_pure ha10] at ka10
      have hAbW64 : ∀ (off v : UInt64) (u1 u2 : SvmState), off.toNat + 8 ≤ 40 → storeU64 argsBuf off v u1 = .ok () u2 →
          u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧ u2 = u1.writeU64 (argsBuf + off) v := fun off v u1 u2 ho hu => by
        unfold storeU64 rawStoreU64 at hu; cases hu
        have hbo := u64_add_nw (a := argsBuf) (b := off) (by omega)
        exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) (fun ⟨_, h2⟩ => by omega), rfl⟩
      have hAbW8 : ∀ (off : UInt64) (v : UInt8) (u1 u2 : SvmState), off.toNat < 40 → storeU8 argsBuf off v u1 = .ok () u2 →
          u2.stackSp = u1.stackSp ∧ (∀ x, ctxBuf.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧ u2 = u1.writeU8 (argsBuf + off) v := fun off v u1 u2 ho hu => by
        unfold storeU8 rawStoreU8 at hu; cases hu
        have hbo := u64_add_nw (a := argsBuf) (b := off) (by omega)
        exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v (fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega), rfl⟩
      obtain ⟨_, b1, hb1, kb1⟩ := bind_ok_elim ka10; have ⟨sp1, mb1, eq1⟩ := hAbW64 0 _ _ _ (by decide) hb1
      obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; have ⟨sp2, mb2, eq2⟩ := hAbW64 8 _ _ _ (by decide) hb2
      obtain ⟨_, b3, hb3, kb3⟩ := bind_ok_elim kb2; have ⟨sp3, mb3, eq3⟩ := hAbW8 9 _ _ _ (by decide) hb3
      obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨sp4, mb4, eq4⟩ := hAbW64 16 _ _ _ (by decide) hb4
      obtain ⟨_, b5, hb5, kb5⟩ := bind_ok_elim kb4; have ⟨sp5, mb5, eq5⟩ := hAbW64 24 _ _ _ (by decide) hb5
      have hSp5 : b5.stackSp = s.stackSp := by rw [sp5, sp4, sp3, sp2, sp1]
      have hMb5 : ∀ x, ctxBuf.toNat ≤ x.toNat → b5.mem x = s.mem x := fun x hx =>
        (mb5 x hx).trans ((mb4 x hx).trans ((mb3 x hx).trans ((mb2 x hx).trans (mb1 x hx))))
      have hB5Args0 : b5.readU64 argsBuf = AccountView.keyPtr mkt := by
        have h8 : (8 : UInt64).toNat = 8 := rfl; have h9 : (9 : UInt64).toNat = 9 := rfl
        have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
        have ha8 := u64_add_nw (a := argsBuf) (b := 8) (by omega)
        have ha9 := u64_add_nw (a := argsBuf) (b := 9) (by omega)
        have ha16 := u64_add_nw (a := argsBuf) (b := 16) (by omega)
        have ha24 := u64_add_nw (a := argsBuf) (b := 24) (by omega)
        have hEq0 : b5.readU64 argsBuf = b1.readU64 argsBuf :=
          readU64_eq_of_memEqRange (by omega) fun x hx => by
            unfold inSpan at hx; rw [eq5, eq4, eq3, eq2]
            rw [UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega),
                UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega),
                mem_writeU8_outside _ _ x _ (fun hIn => by unfold inSpan at hIn; rw [ha9] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega),
                UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega)]
        rw [hEq0, eq1, show argsBuf + 0 = argsBuf from u64_add_0 argsBuf, SvmState.readU64_writeU64_same]
      let fLData := if tl != 0 then takerData else lpData
      let fSData := if tl != 0 then lpData else takerData
      have hL2 : UserSecurity.ValidLayout2 dData (AccountView.dataPtr mkt) fLData fSData := by
        dsimp only [fLData, fSData]; split; exact hL2Base; exact validLayout2_swap hL2Base
      have hSpanPair : ∀ x, (¬ inSpanNat takerData PflOff.size.toNat x ∧ ¬ inSpanNat lpData PflOff.size.toNat x) →
          ¬ inSpanNat fLData PflOff.size.toNat x ∧ ¬ inSpanNat fSData PflOff.size.toNat x := fun x ⟨h1, h2⟩ => by
        dsimp only [fLData, fSData]; split; exact ⟨h1, h2⟩; exact ⟨h2, h1⟩
      have hPflPair : ∀ pData, (pData = takerData ∨ pData = lpData) → (pData = fLData ∨ pData = fSData) := fun p hp => by
        dsimp only [fLData, fSData]; split; exact hp; exact hp.symm
      obtain ⟨b6, hSp6Le, hSp6Dr, hStk6, hOut6, hLeg6, kb6⟩ : ∃ b6 : SvmState,
          b6.stackSp.toNat ≤ b5.stackSp.toNat ∧ b5.stackSp.toNat ≤ b6.stackSp.toNat + 3200 ∧
          (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → b6.mem x = b5.mem x) ∧
          (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat dData DexOff.size.toNat x →
            ¬ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat x →
            ¬ inSpanNat takerData PflOff.size.toNat x → ¬ inSpanNat lpData PflOff.size.toNat x →
            b6.mem x = b5.mem x) ∧
          (∀ (pData slotB : Ptr), (pData = takerData ∨ pData = lpData) → slotB.toNat < MAX_LEGS.toNat →
            b5.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 →
            LeanSVM.Verify.readPubkey b5 (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey b5 (AccountView.keyPtr mkt) →
            (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → b6.mem x = b5.mem x) ∧
            (∀ x, inSpanNat pData 4 x → b6.mem x = b5.mem x)) ∧
          Program.settleMatcherOffersLoop dData takerData lpData ctxBuf (i + 1) b6 = .ok () s' := by
        by_cases hM4 : (mode == 4) = true
        · simp only [hM4, ↓reduceIte] at kb5
          obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5
          have ⟨hOut, hLe, hDr, hStk⟩ := tradeNettedCore_frame_outside hL2 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hb6
          refine ⟨b6, hLe, hDr, fun x h1 h2 => hStk x (by rw [hSp5]; omega) h2,
            fun x hx hD hM hT hL => hOut x hx hD hM (hSpanPair x ⟨hT, hL⟩).1 (hSpanPair x ⟨hT, hL⟩).2,
            fun pData slotB hp hsl hActB hMkNe => ?_, kb6⟩
          have hRes := tradeNettedCore_preserves_other_leg hL2 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hsl (hPflPair pData hp) hActB
            (by rw [hB5Args0]; exact hMkNe)
            ⟨by rw [hB5Args0]; exact hMkKLo, by rw [hB5Args0]; exact hMkKHi, fun x hx => by
              rw [hB5Args0] at hx; have hd := hMkKDisj x hx; exact ⟨hd.1, hd.2.1, (hSpanPair x ⟨hd.2.2.1, hd.2.2.2.1⟩).1, (hSpanPair x ⟨hd.2.2.1, hd.2.2.2.1⟩).2⟩⟩ hb6
          exact ⟨hRes.1, hRes.2.1⟩
        · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at kb5
          obtain ⟨_, b6, hb6, kb6⟩ := bind_ok_elim kb5
          have ⟨hLe, hDr, hStk⟩ := ss_tradeCore (lo := ctxBuf.toNat) hL2 b5 () b6 (by rw [hSp5]; omega) (by rw [hSp5]; exact hSpHi) (by omega) hb6
          have hOut := tradeCore_frame_outside hL2 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hb6
          refine ⟨b6, hLe, by omega, hStk,
            fun x hx hD hM hT hL => hOut.1 x hx hD hM (hSpanPair x ⟨hT, hL⟩).1 (hSpanPair x ⟨hT, hL⟩).2,
            fun pData slotB hp hsl hActB hMkNe => ?_, kb6⟩
          have hRes := tradeCore_preserves_other_leg hL2 (by rw [hSp5]; omega) (by rw [hSp5]; omega) hsl (hPflPair pData hp) hActB
            (by rw [hB5Args0]; exact hMkNe)
            ⟨by rw [hB5Args0]; exact hMkKLo, by rw [hB5Args0]; exact hMkKHi, fun x hx => by
              rw [hB5Args0] at hx; have hd := hMkKDisj x hx; exact hSpanPair x ⟨hd.2.2.1, hd.2.2.2.1⟩⟩ hb6
          exact ⟨hRes.1, hRes.2.1⟩
      have hStkEq : ∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → b6.mem x = s.mem x := fun x h1 h2 =>
        (hStk6 x h1 h2).trans (hMb5 x h1)
      have hCtxRd6 : ∀ off : UInt64, off.toNat + 8 ≤ 40 → b6.readU64 (ctxBuf + off) = s.readU64 (ctxBuf + off) := fun off ho => by
        have hbo := u64_add_nw (a := ctxBuf) (b := off) (by omega)
        exact readU64_eq_of_memEqRange (by omega) fun x hx => hStkEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)
      have hArr6 : ∀ (l : Nat) (hl : l < k.toNat), b6.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'(by rw [hLen]; exact hl) := fun l hl => by
        have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
          have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
          rw [UInt64.toNat_mul, hlN, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
        have hMl := u64_add_nw (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
        exact (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
          hStkEq x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)).trans (hArr l hl)
      have h1N : (i + 1).toNat = i.toNat + 1 := u64_add_nw (a := i) (b := 1) (by have : MAX_LEGS.toNat = 8 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
      have hSp6Rem : r * 3200 ≤ b6.stackSp.toNat := by
        rw [hSp5] at hSp6Dr
        have h1 : r * 3200 + 3200 ≤ s.stackSp.toNat := by rw [← Nat.succ_mul]; exact hSpLo
        exact Nat.le_of_add_le_add_right (Nat.le_trans h1 hSp6Dr)
      have ⟨ihOut, ihLeg⟩ := ih (i + 1) (by omega) b6 hSp6Rem (by rw [hSp5] at hSp6Le; exact Nat.le_trans hSp6Le hSpHi)
        ((hCtxRd6 8 (by decide)).trans hCtx8) ((hCtxRd6 24 (by decide)).trans hCtx24) ((hCtxRd6 32 (by decide)).trans hCtx32) hArr6 kb6
      refine ⟨fun x hx hD hT hL hM => (ihOut x hx hD hT hL hM).trans ((hOut6 x hx hD (hM mkt hMktIn) hT hL).trans (hMb5 x (by omega))),
        fun pData slotB hp hsl hActS hMkNeS => ?_⟩
      have hPNW : pData.toNat + PflOff.size.toNat < 2 ^ 64 := hp.elim (fun h => h ▸ hTNW) (fun h => h ▸ hLNW)
      have hPLo : ACC_MEM_LO.toNat ≤ pData.toNat := hp.elim (fun h => h ▸ hTAcc) (fun h => h ▸ hLAcc)
      have hLpN := legPtrAt_toNat hPNW hsl; have hLpHi := legPtrAt_nw hPNW hsl
      have hLpLo : ACC_MEM_LO.toNat ≤ (Program.legPtrAt pData slotB).toNat := by rw [hLpN]; unfold legByteOff; omega
      have hMkOff := u64_add_nw (a := Program.legPtrAt pData slotB) (b := LegOff.market) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
      have hActB5 : b5.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 := by
        change b5.mem _ ≠ 0; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0, hMb5 _ (by omega)]
        change s.mem _ ≠ 0 at hActS; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActS; exact hActS
      have hMkEqB5 : ∀ m ∈ mkts, LeanSVM.Verify.readPubkey b5 (Program.legPtrAt pData slotB + LegOff.market) = LeanSVM.Verify.readPubkey s (Program.legPtrAt pData slotB + LegOff.market) ∧
          LeanSVM.Verify.readPubkey b5 (AccountView.keyPtr m) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr m) := fun m hm => by
        have ⟨_, hMLo', hMHi', _⟩ := hMktsOk m hm
        exact ⟨ChainOpSplSwaps.readPubkey_eq_of_mem_agree (by rw [hMkOff]; omega) (by rw [hMkOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) fun x hx _ => hMb5 x (by omega),
               ChainOpSplSwaps.readPubkey_eq_of_mem_agree hMLo' (Nat.le_of_lt hMHi') fun x hx _ => hMb5 x (by omega)⟩
      have hMkNeB5 : LeanSVM.Verify.readPubkey b5 (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey b5 (AccountView.keyPtr mkt) := by
        rw [(hMkEqB5 mkt hMktIn).1, (hMkEqB5 mkt hMktIn).2]; exact hMkNeS mkt hMktIn
      have ⟨hLg6, hMg6⟩ := hLeg6 pData slotB hp hsl hActB5 hMkNeB5
      have hActB6 : b6.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 := by
        change b6.mem _ ≠ 0; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0,
          hLg6 _ ⟨Nat.le_refl _, by have : PflOff.legStride.toNat = 104 := rfl; omega⟩]
        change b5.mem _ ≠ 0 at hActB5; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActB5; exact hActB5
      have hMkNeB6 : ∀ m ∈ mkts, LeanSVM.Verify.readPubkey b6 (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey b6 (AccountView.keyPtr m) := fun m hm => by
        have ⟨_, hMLo', hMHi', hMDisj'⟩ := hMktsOk m hm
        have h1' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := b6) (s2 := b5) (by rw [hMkOff]; omega) (by rw [hMkOff]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega) fun x _ hx =>
          hLg6 x ⟨by unfold inSpanNat at hx; rw [hMkOff] at hx; omega, by unfold inSpanNat at hx; rw [hMkOff] at hx; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega⟩
        have h2' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := b6) (s2 := b5) hMLo' (Nat.le_of_lt hMHi') fun x hxLo hx =>
          let hd := hMDisj' x hx; hOut6 x hxLo hd.1 (hd.2.2.2.2 mkt hMktIn) hd.2.2.1 hd.2.2.2.1
        rw [h1', h2', (hMkEqB5 m hm).1, (hMkEqB5 m hm).2]; exact hMkNeS m hm
      have ⟨hLgTail, hMgTail⟩ := ihLeg pData slotB hp hsl hActB6 hMkNeB6
      exact ⟨fun x hx => (hLgTail x hx).trans ((hLg6 x hx).trans (hMb5 x (by unfold inSpanNat at hx; omega))),
             fun x hx => (hMgTail x hx).trans ((hMg6 x hx).trans (hMb5 x (by unfold inSpanNat at hx; omega)))⟩
    · simp only [hik, ↓reduceIte] at k1; cases k1
      exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Post-CPI stack setup helper for Op 23 (`validateMatcherHeader` + `freshCtx`/`argsBuf`/`ctxBuf` stores). -/
private theorem op23_matcher_p1_post_cpi
    {dex takerPfl lpPfl matcherCtx afterMkts : AccountView}
    {ixS : LeanSVM.ByteSlice} {n pid kU preSeq mktArr ctxBuf : Ptr} {mkts : List AccountView}
    {sPrep sCpi sPost : SvmState}
    (hk8 : kU.toNat ≤ MAX_LEGS.toNat) (hMktsLen : mkts.length = kU.toNat)
    (hCtxMkt : ctxBuf.toNat + 56 ≤ mktArr.toNat) (hMktHi : mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat)
    (hCtxLo : 30000 ≤ ctxBuf.toNat)
    (hCpiSpLe : sCpi.stackSp.toNat ≤ ctxBuf.toNat) (hCpiSpDr : ctxBuf.toNat - 256 ≤ sCpi.stackSp.toNat)
    (hCpiStk : ∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sCpi.mem x = sPrep.mem x)
    (hPrepArr : ∀ (l : Nat) (hl : l < mkts.length), sPrep.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl)
    (kCpi : (do
        Program.validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
        let trailCnt := if n > 6 + kU then n - (6 + kU) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 kU; storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ixS.ptr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx); storeU64 ctxBuf 24 kU; storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0) sCpi = .ok () sPost) :
    ∃ (argsBuf : Ptr) (w5 : SvmState),
      argsBuf.toNat + 40 ≤ ctxBuf.toNat ∧ 8 * 3200 ≤ w5.stackSp.toNat ∧ w5.stackSp.toNat ≤ ctxBuf.toNat ∧
      w5.readU64 (ctxBuf + 8) = mktArr ∧ w5.readU64 (ctxBuf + 24) = kU ∧ w5.readU64 (ctxBuf + 32) = argsBuf ∧
      (∀ (l : Nat) (hl : l < mkts.length), w5.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w5.mem x = sCpi.mem x) ∧
      Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0 w5 = .ok () sPost := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hAlign40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have hSA : ∀ (sz : UInt64) (u1 u2 : SvmState) (r : Ptr), stackAlloc sz u1 = .ok r u2 →
      r = u1.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ u2.stackSp = r ∧ u2.mem = u1.mem := fun _ _ _ _ h => by
    unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl⟩
  have hSt64 : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧ u2 = u1.writeU64 (base + off) v := fun base off v u1 u2 hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨_, h2⟩ => by omega, rfl⟩
  obtain ⟨_, v0, hv0, kv0⟩ := bind_ok_elim kCpi; rw [op23_validateMatcherHeader_pure hv0] at kv0
  obtain ⟨freshCtx, v1, hv1, kv1⟩ := bind_ok_elim kv0; have ⟨hFc, hv1Sp, hv1M⟩ := hSA 40 _ _ _ hv1; rw [hAlign40] at hFc
  have hFcN : freshCtx.toNat = sCpi.stackSp.toNat - 40 := by rw [hFc, u64_sub_nw (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  obtain ⟨_, v2, hv2, kv2⟩ := bind_ok_elim kv1; have ⟨spv2, mv2, _⟩ := hSt64 freshCtx 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hv2
  obtain ⟨_, v3, hv3, kv3⟩ := bind_ok_elim kv2; have ⟨spv3, mv3, _⟩ := hSt64 freshCtx 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hv3
  obtain ⟨_, v4, hv4, kv4⟩ := bind_ok_elim kv3; have ⟨spv4, mv4, _⟩ := hSt64 freshCtx 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hv4
  obtain ⟨_, v5, hv5, kv5⟩ := bind_ok_elim kv4; have ⟨spv5, mv5, _⟩ := hSt64 freshCtx 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hv5
  obtain ⟨_, v6, hv6, kv6⟩ := bind_ok_elim kv5; have ⟨spv6, mv6, _⟩ := hSt64 freshCtx 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hv6
  obtain ⟨argsBuf, v7, hv7, kv7⟩ := bind_ok_elim kv6; have ⟨hAb, hv7Sp, hv7M⟩ := hSA 40 _ _ _ hv7; rw [hAlign40] at hAb
  have hV6Sp : v6.stackSp = freshCtx := by rw [spv6, spv5, spv4, spv3, spv2, hv1Sp]
  have hAbN : argsBuf.toNat = freshCtx.toNat - 40 := by rw [hAb, hV6Sp, u64_sub_nw (by have : (40 : UInt64).toNat = 40 := rfl; omega)]; rfl
  obtain ⟨_, v8, hv8, kv8⟩ := bind_ok_elim kv7; have ⟨spv8, mv8, _⟩ := hSt64 argsBuf 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hv8
  obtain ⟨_, w1, hw1, kw1⟩ := bind_ok_elim kv8; have ⟨spw1, mw1, _⟩ := hSt64 ctxBuf 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hw1
  obtain ⟨_, w2, hw2, kw2⟩ := bind_ok_elim kw1; have ⟨spw2, mw2, ew2⟩ := hSt64 ctxBuf 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hw2
  obtain ⟨_, w3, hw3, kw3⟩ := bind_ok_elim kw2; have ⟨spw3, mw3, ew3⟩ := hSt64 ctxBuf 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hw3
  obtain ⟨_, w4, hw4, kw4⟩ := bind_ok_elim kw3; have ⟨spw4, mw4, ew4⟩ := hSt64 ctxBuf 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hw4
  obtain ⟨_, w5, hw5, kw5⟩ := bind_ok_elim kw4; have ⟨spw5, mw5, ew5⟩ := hSt64 ctxBuf 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hw5
  have hW5Sp : w5.stackSp = argsBuf := by rw [spw5, spw4, spw3, spw2, spw1, spv8, hv7Sp]
  have hW5Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → w5.mem x = sCpi.mem x := fun x hx =>
    (mw5 x hx).trans ((mw4 x hx).trans ((mw3 x hx).trans ((mw2 x hx).trans ((mw1 x hx).trans ((mv8 x hx).trans
      (by rw [hv7M]; exact (mv6 x hx).trans ((mv5 x hx).trans ((mv4 x hx).trans ((mv3 x hx).trans ((mv2 x hx).trans (by rw [hv1M])))))))))))
  have hW5MktArr : ∀ x, mktArr.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → w5.mem x = sPrep.mem x := fun x h1 h2 => by
    have hOut : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ mktArr.toNat → storeU64 base off v u1 = .ok () u2 → u2.mem x = u1.mem x := fun b o v u1 u2 hBnd hu => by
      unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := b) (b := o) (by omega)
      exact UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) (fun ⟨_, h2'⟩ => by omega)
    have h0' : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [hOut ctxBuf 32 _ _ _ (by omega) hw5, hOut ctxBuf 24 _ _ _ (by omega) hw4, hOut ctxBuf 16 _ _ _ (by omega) hw3,
        hOut ctxBuf 8 _ _ _ (by omega) hw2, hOut ctxBuf 0 _ _ _ (by omega) hw1, hOut argsBuf 32 _ _ _ (by omega) hv8,
        hv7M, hOut freshCtx 32 _ _ _ (by omega) hv6, hOut freshCtx 24 _ _ _ (by omega) hv5, hOut freshCtx 16 _ _ _ (by omega) hv4,
        hOut freshCtx 8 _ _ _ (by omega) hv3, hOut freshCtx 0 _ _ _ (by omega) hv2, hv1M]
    exact hCpiStk x (by omega) h2
  have hC8 := u64_add_nw (a := ctxBuf) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
  have hC16 := u64_add_nw (a := ctxBuf) (b := 16) (by have : (16 : UInt64).toNat = 16 := rfl; omega)
  have hC24 := u64_add_nw (a := ctxBuf) (b := 24) (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have hC32 := u64_add_nw (a := ctxBuf) (b := 32) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hW5Rd8 : w5.readU64 (ctxBuf + 8) = mktArr := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hEq := readU64_eq_of_memEqRange (s1 := w5) (s2 := w2) (a := ctxBuf + 8) (by omega) fun x hx => by
      unfold inSpan at hx; rw [ew5, ew4, ew3]
      rw [UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega),
          UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega)]
    rw [hEq, ew2, SvmState.readU64_writeU64_same]
  have hW5Rd24 : w5.readU64 (ctxBuf + 24) = kU := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl
    have hEq := readU64_eq_of_memEqRange (s1 := w5) (s2 := w4) (a := ctxBuf + 24) (by omega) fun x hx => by
      unfold inSpan at hx; rw [ew5]; exact UserSecurity.mem_writeU64_outside_pure _ _ x _ (by omega) (fun ⟨h1, _⟩ => by omega)
    rw [hEq, ew4, SvmState.readU64_writeU64_same]
  have hW5Rd32 : w5.readU64 (ctxBuf + 32) = argsBuf := by rw [ew5, SvmState.readU64_writeU64_same]
  have hW5Arr : ∀ (l : Nat) (hl : l < mkts.length), w5.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl := fun l hl => by
    have hl8 : (UInt64.ofNat l * 8).toNat = l * 8 := by
      have hlN : (UInt64.ofNat l).toNat = l := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
      rw [UInt64.toNat_mul, hlN, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]
    have hMl := u64_add_nw (a := mktArr) (b := UInt64.ofNat l * 8) (by rw [hl8]; have : MAX_LEGS.toNat = 8 := rfl; omega)
    exact (readU64_eq_of_memEqRange (by have : MAX_LEGS.toNat = 8 := rfl; omega) fun x hx =>
      hW5MktArr x (by unfold inSpan at hx; omega) (by unfold inSpan at hx; have : (8 : UInt64).toNat = 8 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)).trans (hPrepArr l hl)
  exact ⟨argsBuf, w5, by omega, by rw [hW5Sp]; omega, by rw [hW5Sp]; omega, hW5Rd8, hW5Rd24, hW5Rd32, hW5Arr, hW5Acc, kw5⟩

/-- Pre-CPI phase of Op 23 (`handleTradeWithMatcher`): parse all accounts, check invariants,
    allocate stack buffers, and execute `prepMatcherOffersLoop` up to the `if n >= 7 + kU` CPI call. -/
private theorem op23_matcher_p1_pre_cpi
    {hCpi : VerifyCpiHandler} {s sPost : SvmState}
    (hCpiW : s.cpiHandler = hCpi) (hSpW : s.stackSp = STACK_MEM_HI)
    (hWf : TxSlotsWellFormed s ACC_MEM_LO)
    (hAllLo : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix', pid) s →
      ∀ a, UserSecurity.AccInTx n acc0 s a → ACC_MEM_LO.toNat ≤ a.toNat)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ (n : UInt64) (dex takerPfl lpPfl matcherProg matcherCtx afterMkts : AccountView)
      (ixS : LeanSVM.ByteSlice) (pid kU preSeq mktArr reqBuf ctxBuf mcLen : Ptr)
      (mkts : List AccountView) (sPrep : SvmState),
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, dex, ixS, pid) s ∧
      UserSecurity.CursorReachableN dex s 0 dex ∧ UserSecurity.CursorReachableN dex s 1 takerPfl ∧
      UserSecurity.CursorReachableN dex s 3 lpPfl ∧ UserSecurity.CursorReachableN dex s 4 matcherProg ∧
      UserSecurity.CursorReachableN dex s 5 matcherCtx ∧
      UserSecurity.CursorReachableN dex s (6 + kU.toNat) afterMkts ∧
      1 ≤ kU.toNat ∧ kU.toNat ≤ MAX_LEGS.toNat ∧ 6 + kU.toNat ≤ n.toNat ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem takerPfl = ABI.nonDupMarker ∧
      s.mem lpPfl = ABI.nonDupMarker ∧ s.mem matcherProg = ABI.nonDupMarker ∧ s.mem matcherCtx = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr takerPfl) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr lpPfl) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ≠ LeanSVM.Verify.readPubkey s pid ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ∧
      mcLen = s.readU64 (matcherCtx + ABI.accDataLenOffset) ∧
      mkts.length = kU.toNat ∧
      (∀ m ∈ mkts, (∃ st, 6 ≤ st ∧ st < n.toNat ∧ UserSecurity.CursorReachableN dex s st m) ∧
        s.mem m = ABI.nonDupMarker ∧ s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET) ∧
      30000 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 56 ≤ reqBuf.toNat ∧
      reqBuf.toNat + 416 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      sPrep.cpiHandler = hCpi ∧ sPrep.stackSp = ctxBuf ∧ sPrep.mem reqBuf = 2 ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s.mem x) ∧
      (∀ (l : Nat) (hl : l < mkts.length), sPrep.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) ∧
      (do
        if n >= 7 + kU then
          SolanaM.require ((← rawLoadU8 afterMkts) == ABI.nonDupMarker) PErr.aliasedAccounts
          Program.cpiCallMatcher matcherProg matcherCtx afterMkts lpPfl reqBuf (((32 + kU * 48) <<< 8) ||| 3)
        else
          Program.cpiCallMatcher matcherProg matcherCtx 0 0 reqBuf (((32 + kU * 48) <<< 8) ||| 1)
        Program.validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
        let trailCnt := if n > 6 + kU then n - (6 + kU) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 kU; storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ixS.ptr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx); storeU64 ctxBuf 24 kU; storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0) sPrep = .ok () sPost := by
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  unfold Program.handleTradeWithMatcher at hCall
  obtain ⟨⟨n, dex, ixS, pid⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨k8, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h2).2] at k
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have ⟨hkB, _⟩ := UserSecurity.require_ok_elim h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨hn6kB, _⟩ := UserSecurity.require_ok_elim h4; subst s4
  obtain ⟨_, s5, h5, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h5).2] at k
  let kU : UInt64 := k8.toUInt64
  have hk1 : 1 ≤ kU.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).1)
  have hk8 : kU.toNat ≤ MAX_LEGS.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((Bool.and_eq_true _ _).mp hkB).2)
  have h6k : (6 + kU).toNat = 6 + kU.toNat := u64_add_nw (a := 6) (b := kU) (by have : (6 : UInt64).toNat = 6 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  have hn6k : 6 + kU.toNat ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn6kB); rw [h6k] at this; exact this
  obtain ⟨takerPfl, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6
  obtain ⟨takerOwner, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨lpPfl, s8, h8, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h8; subst s8
  obtain ⟨matcherProg, s9, h9, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h9; subst s9
  obtain ⟨matcherCtx, s10, h10, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h10; subst s10
  obtain ⟨mkt0, s11, h11, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h11; subst s11
  obtain ⟨_, t1, ht1, k⟩ := bind_ok_elim k; have ⟨ndDex, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ht1; subst t1
  obtain ⟨_, t2, ht2, k⟩ := bind_ok_elim k; have ⟨ndTp, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ht2; subst t2
  obtain ⟨_, t3, ht3, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok ht3).2] at k
  obtain ⟨_, t4, ht4, k⟩ := bind_ok_elim k; have ⟨ndLp, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ht4; subst t4
  obtain ⟨_, t5, ht5, k⟩ := bind_ok_elim k; have ⟨ndMp, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ht5; subst t5
  obtain ⟨_, t6, ht6, k⟩ := bind_ok_elim k; have ⟨ndMc, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ht6; subst t6
  obtain ⟨_, t7, ht7, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure ht7).1] at k
  obtain ⟨_, t8, ht8, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ht8] at k
  obtain ⟨_, t9, ht9, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ht9] at k
  obtain ⟨_, t10, ht10, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ht10] at k
  obtain ⟨_, t11, ht11, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ht11] at k
  obtain ⟨_, t12, ht12, k⟩ := bind_ok_elim k; have ⟨_, hTpNeLpK⟩ := ChainOpSplSwaps.requireKeyNe_ok ht12; subst t12
  obtain ⟨_, t13, ht13, k⟩ := bind_ok_elim k; have ⟨_, _, hDexLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ht13; subst t13
  obtain ⟨_, t14, ht14, k⟩ := bind_ok_elim k; have ⟨_, _, hTpLen, hTpMag⟩ := UserSecurity.checkOwnedMagic_ok_pure ht14; subst t14
  obtain ⟨_, t15, ht15, k⟩ := bind_ok_elim k; have ⟨_, _, hLpLen, hLpMag⟩ := UserSecurity.checkOwnedMagic_ok_pure ht15; subst t15
  obtain ⟨_, t16, ht16, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ht16).1] at k
  obtain ⟨_, t17, ht17, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ht17).1] at k
  obtain ⟨_, t18, ht18, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ht18).1] at k
  obtain ⟨_, t19, ht19, k⟩ := bind_ok_elim k
  have ht19S : t19 = s := by
    unfold Program.pubkeyIsZero at ht19
    obtain ⟨_, q1, hq1, ht19⟩ := bind_ok_elim ht19; rw [(UserSecurity.loadU64_ok_pure hq1).2] at ht19
    obtain ⟨_, q2, hq2, ht19⟩ := bind_ok_elim ht19; rw [(UserSecurity.loadU64_ok_pure hq2).2] at ht19
    obtain ⟨_, q3, hq3, ht19⟩ := bind_ok_elim ht19; rw [(UserSecurity.loadU64_ok_pure hq3).2] at ht19
    obtain ⟨_, q4, hq4, ht19⟩ := bind_ok_elim ht19; rw [(UserSecurity.loadU64_ok_pure hq4).2] at ht19; cases ht19; rfl
  subst t19
  obtain ⟨_, t20, ht20, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ht20).2] at k
  obtain ⟨_, t21, ht21, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ht21).1] at k
  obtain ⟨_, t22, ht22, k⟩ := bind_ok_elim k
  have ht22S : t22 = s := by unfold AccountView.isExecutable at ht22; obtain ⟨_, q1, hq1, ht22⟩ := bind_ok_elim ht22; rw [(UserSecurity.loadU8_ok_pure hq1).2] at ht22; cases ht22; rfl
  subst t22
  obtain ⟨_, t23, ht23, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ht23).2] at k
  obtain ⟨_, t24, ht24, k⟩ := bind_ok_elim k; have ⟨_, hMpNePid⟩ := ChainOpSplSwaps.requireKeyNe_ok ht24; subst t24
  obtain ⟨_, t25, ht25, k⟩ := bind_ok_elim k; have ⟨_, hMcOwnMp⟩ := ChainOpSplSwaps.requireKeyEq_ok ht25; subst t25
  obtain ⟨mcLen, t26, ht26, k⟩ := bind_ok_elim k
  have ⟨hmcLen, ht26S⟩ : mcLen = s.readU64 (matcherCtx + ABI.accDataLenOffset) ∧ t26 = s := by
    unfold AccountView.dataLen rawLoadU64 at ht26; cases ht26; exact ⟨rfl, rfl⟩
  subst t26
  obtain ⟨_, t27, ht27, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ht27).2] at k
  obtain ⟨preSeq, t28, ht28, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ht28).2] at k
  have hCR0 : UserSecurity.CursorReachableN dex s 0 dex := .zero
  have hCR1 : UserSecurity.CursorReachableN dex s 1 takerPfl := .next hCR0 h6
  have hCR3 : UserSecurity.CursorReachableN dex s 3 lpPfl := .next (.next hCR1 h7) h8
  have hCR4 : UserSecurity.CursorReachableN dex s 4 matcherProg := .next hCR3 h9
  have hCR5 : UserSecurity.CursorReachableN dex s 5 matcherCtx := .next hCR4 h10
  have hCR6 : UserSecurity.CursorReachableN dex s 6 mkt0 := .next hCR5 h11
  obtain ⟨curSlot, t29, ht29, kt29⟩ := bind_ok_elim k
  have ⟨c29, _, le29, dr29, m29⟩ := (cfs_getClockSlot (R := fun _ => False)).2 s curSlot t29 (by rw [hSpW]; decide) (by rw [hSpW]; exact Nat.le_refl _) ht29
  obtain ⟨mktArr, a1, ha1, ka1⟩ := bind_ok_elim kt29
  obtain ⟨reqBuf, a2, ha2, ka2⟩ := bind_ok_elim ka1
  obtain ⟨ctxBuf, a3, ha3, ka3⟩ := bind_ok_elim ka2
  have hAlign64 : ((64 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 64 := by decide
  have hAlign416 : ((416 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 416 := by decide
  have hAlign56 : ((56 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 56 := by decide
  have hSA : ∀ (sz : UInt64) (u1 u2 : SvmState) (r : Ptr), stackAlloc sz u1 = .ok r u2 →
      r = u1.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ u2.stackSp = r ∧ u2.mem = u1.mem ∧ u2.cpiHandler = u1.cpiHandler := fun _ _ _ _ h => by
    unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  have ⟨hmktArr, ha1Sp, ha1Mem, ha1Cpi⟩ := hSA 64 _ _ _ ha1
  have ⟨hreqBuf, ha2Sp, ha2Mem, ha2Cpi⟩ := hSA 416 _ _ _ ha2
  have ⟨hctxBuf, ha3Sp, ha3Mem, ha3Cpi⟩ := hSA 56 _ _ _ ha3
  rw [hAlign64] at hmktArr; rw [hAlign416, ha1Sp] at hreqBuf; rw [hAlign56, ha2Sp] at hctxBuf
  have hT29Sp : 32000 ≤ t29.stackSp.toNat ∧ t29.stackSp.toNat ≤ STACK_MEM_HI.toNat := by rw [hSpW] at dr29 le29; omega
  have hMktArrN : mktArr.toNat = t29.stackSp.toNat - 64 := by rw [hmktArr, u64_sub_nw (by have : (64 : UInt64).toNat = 64 := rfl; omega)]; rfl
  have hReqBufN : reqBuf.toNat = t29.stackSp.toNat - 480 := by rw [hreqBuf, u64_sub_nw (a := mktArr) (b := 416) (by have : (416 : UInt64).toNat = 416 := rfl; omega), hMktArrN]; have : (416 : UInt64).toNat = 416 := rfl; omega
  have hCtxBufN : ctxBuf.toNat = t29.stackSp.toNat - 536 := by rw [hctxBuf, u64_sub_nw (a := reqBuf) (b := 56) (by have : (56 : UInt64).toNat = 56 := rfl; omega), hReqBufN]; have : (56 : UInt64).toNat = 56 := rfl; omega
  have hSt8 : ∀ (base off : Ptr) (v : UInt8) (u1 u2 : SvmState), base.toNat + off.toNat < STACK_MEM_HI.toNat →
      storeU8 base off v u1 = .ok () u2 → u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun base off v u1 u2 hHi hu => by
    unfold storeU8 rawStoreU8 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact ⟨rfl, rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  have hSt64 : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 → u2.cpiHandler = u1.cpiHandler ∧ u2.stackSp = u1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) ∧ u2 = u1.writeU64 (base + off) v := fun base off v u1 u2 hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact ⟨rfl, rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨_, h2⟩ => by omega, rfl⟩
  have hReqOut64 : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      (base.toNat + off.toNat + 8 ≤ reqBuf.toNat ∨ reqBuf.toNat < base.toNat + off.toNat) → storeU64 base off v u1 = .ok () u2 → u2.mem reqBuf = u1.mem reqBuf := fun base off v u1 u2 hHi hDisj hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact UserSecurity.mem_writeU64_outside_pure _ _ reqBuf v (by omega) fun ⟨h1, h2⟩ => by omega
  obtain ⟨_, r1, hr1, kr1⟩ := bind_ok_elim ka3; have ⟨rcp1, rsp1, rm1⟩ := hSt8 reqBuf 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hr1
  have hR1Req : r1.mem reqBuf = 2 := by unfold storeU8 rawStoreU8 at hr1; cases hr1; simp only [u64_add_0, SvmState.writeU8, beq_self_eq_true, ↓reduceIte]
  obtain ⟨_, r2, hr2, kr2⟩ := bind_ok_elim kr1; have ⟨rcp2, rsp2, rm2⟩ := hSt8 reqBuf 1 _ _ _ (by have : (1 : UInt64).toNat = 1 := rfl; omega) hr2
  have hR2Req : r2.mem reqBuf = r1.mem reqBuf := by
    unfold storeU8 rawStoreU8 at hr2; cases hr2; have h1 := u64_add_nw (a := reqBuf) (b := 1) (by have : (1 : UInt64).toNat = 1 := rfl; omega)
    exact mem_writeU8_outside _ _ reqBuf _ fun hIn => by unfold inSpan at hIn; rw [h1] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega
  obtain ⟨_, r3, hr3, kr3⟩ := bind_ok_elim kr2; rw [(UserSecurity.loadU64_ok_pure hr3).2] at kr3
  obtain ⟨_, r4, hr4, kr4⟩ := bind_ok_elim kr3; have ⟨rcp4, rsp4, rm4, _⟩ := hSt64 reqBuf 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hr4
  obtain ⟨_, r5, hr5, kr5⟩ := bind_ok_elim kr4; have ⟨rcp5, rsp5, rm5, _⟩ := hSt64 reqBuf 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hr5
  obtain ⟨_, r6, hr6, kr6⟩ := bind_ok_elim kr5; have ⟨rcp6, rsp6, rm6, _⟩ := hSt64 reqBuf 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hr6
  obtain ⟨_, u1, hu1, ku1⟩ := bind_ok_elim kr6; have ⟨ucp1, usp1, um1, _⟩ := hSt64 ctxBuf 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hu1
  obtain ⟨_, u2, hu2, ku2⟩ := bind_ok_elim ku1; have ⟨ucp2, usp2, um2, _⟩ := hSt64 ctxBuf 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hu2
  obtain ⟨_, u3, hu3, ku3⟩ := bind_ok_elim ku2; have ⟨ucp3, usp3, um3, _⟩ := hSt64 ctxBuf 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hu3
  obtain ⟨_, u4, hu4, ku4⟩ := bind_ok_elim ku3; have ⟨ucp4, usp4, um4, heq4⟩ := hSt64 ctxBuf 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hu4
  obtain ⟨_, u5, hu5, ku5⟩ := bind_ok_elim ku4; have ⟨ucp5, usp5, um5, heq5⟩ := hSt64 ctxBuf 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hu5
  obtain ⟨_, u6, hu6, ku6⟩ := bind_ok_elim ku5; have ⟨ucp6, usp6, um6, heq6⟩ := hSt64 ctxBuf 40 _ _ _ (by have : (40 : UInt64).toNat = 40 := rfl; omega) hu6
  obtain ⟨_, u7, hu7, ku7⟩ := bind_ok_elim ku6; have ⟨ucp7, usp7, um7, heq7⟩ := hSt64 ctxBuf 48 _ _ _ (by have : (48 : UInt64).toNat = 48 := rfl; omega) hu7
  have hU7Req : u7.mem reqBuf = 2 := by
    have h0' : (0 : UInt64).toNat = 0 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl; have h16 : (16 : UInt64).toNat = 16 := rfl
    have h24 : (24 : UInt64).toNat = 24 := rfl; have h32 : (32 : UInt64).toNat = 32 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    rw [hReqOut64 ctxBuf 48 _ _ _ (by omega) (Or.inl (by omega)) hu7, hReqOut64 ctxBuf 40 _ _ _ (by omega) (Or.inl (by omega)) hu6,
        hReqOut64 ctxBuf 32 _ _ _ (by omega) (Or.inl (by omega)) hu5, hReqOut64 ctxBuf 24 _ _ _ (by omega) (Or.inl (by omega)) hu4,
        hReqOut64 ctxBuf 16 _ _ _ (by omega) (Or.inl (by omega)) hu3, hReqOut64 ctxBuf 8 _ _ _ (by omega) (Or.inl (by omega)) hu2,
        hReqOut64 ctxBuf 0 _ _ _ (by omega) (Or.inl (by omega)) hu1, hReqOut64 reqBuf 24 _ _ _ (by omega) (Or.inr (by omega)) hr6,
        hReqOut64 reqBuf 16 _ _ _ (by omega) (Or.inr (by omega)) hr5, hReqOut64 reqBuf 8 _ _ _ (by omega) (Or.inr (by omega)) hr4, hR2Req, hR1Req]
  have hU7Cpi : u7.cpiHandler = hCpi := by rw [ucp7, ucp6, ucp5, ucp4, ucp3, ucp2, ucp1, rcp6, rcp5, rcp4, rcp2, rcp1, ha3Cpi, ha2Cpi, ha1Cpi]; exact c29.trans hCpiW
  have hU7Sp : u7.stackSp = ctxBuf := by rw [usp7, usp6, usp5, usp4, usp3, usp2, usp1, rsp6, rsp5, rsp4, rsp2, rsp1, ha3Sp]
  have hU7Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u7.mem x = s.mem x := fun x hx =>
    (um7 x hx).trans ((um6 x hx).trans ((um5 x hx).trans ((um4 x hx).trans ((um3 x hx).trans ((um2 x hx).trans ((um1 x hx).trans
      ((rm6 x hx).trans ((rm5 x hx).trans ((rm4 x hx).trans ((rm2 x hx).trans ((rm1 x hx).trans
        (by rw [ha3Mem, ha2Mem, ha1Mem]; exact m29 x hx id))))))))))))
  have hC24 := u64_add_nw (a := ctxBuf) (b := 24) (by have : (24 : UInt64).toNat = 24 := rfl; omega)
  have hC32 := u64_add_nw (a := ctxBuf) (b := 32) (by have : (32 : UInt64).toNat = 32 := rfl; omega)
  have hC40 := u64_add_nw (a := ctxBuf) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega)
  have hC48 := u64_add_nw (a := ctxBuf) (b := 48) (by have : (48 : UInt64).toNat = 48 := rfl; omega)
  have hEq0 : u7.readU64 (ctxBuf + 24) = mktArr ∧ u7.readU64 (ctxBuf + 32) = reqBuf ∧ u7.readU64 (ctxBuf + 40) = kU := by
    have h8 : (8 : UInt64).toNat = 8 := rfl; have h24 : (24 : UInt64).toNat = 24 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl; have h40 : (40 : UInt64).toNat = 40 := rfl; have h48 : (48 : UInt64).toNat = 48 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [heq7, heq6, heq5, heq4]
      rw [UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          SvmState.readU64_writeU64_same]
    · rw [heq7, heq6, heq5]
      rw [UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          SvmState.readU64_writeU64_same]
    · rw [heq7, heq6]
      rw [UserSecurity.readU64_writeU64_disjoint_pure _ _ _ _ (by omega) (by omega) (Or.inr (by omega)),
          SvmState.readU64_writeU64_same]
  obtain ⟨afterMkts, sPrep, hPrep, kPrep⟩ := bind_ok_elim ku7
  obtain ⟨mkts, hMktsLen, hPrepCpi, hPrepSp, hPrepAcc, _, hPrepReq, hAfReach, _, hPrepArr, hMktsValid⟩ :=
    op23_prep_loop_mem (s0 := s) (n := n) (dex := dex) (ctxBuf := ctxBuf) (reqBuf := reqBuf) (mktArr := mktArr) (k := kU)
      (hAllLo n dex ixS pid h0) (hWf n dex ixS pid h0).1 hk8 hn6k (by omega) (by omega) (by omega) 8 0 (by decide) (Nat.zero_le _) mkt0 afterMkts u7 sPrep hU7Acc hCR6 hEq0.1 hEq0.2.1 hEq0.2.2 hPrep
  exact ⟨n, dex, takerPfl, lpPfl, matcherProg, matcherCtx, afterMkts, ixS, pid, kU, preSeq, mktArr, reqBuf, ctxBuf, mcLen, mkts, sPrep,
    h0, hCR0, hCR1, hCR3, hCR4, hCR5, hAfReach, hk1, hk8, hn6k, ndDex, ndTp, ndLp, ndMp, ndMc,
    hDexLen, hTpLen, hLpLen, hTpMag, hLpMag, hTpNeLpK, hMpNePid, hMcOwnMp, hmcLen, by rw [hMktsLen]; rfl, hMktsValid,
    by omega, by omega, by omega, by omega, hPrepCpi.trans hU7Cpi, hPrepSp.trans hU7Sp, hPrepReq.trans hU7Req,
    fun x hx => (hPrepAcc x hx).trans (hU7Acc x hx),
    fun l hl => by simpa only [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] using hPrepArr l hl, kPrep⟩

/-- Phase 1 of Op 23 (`handleTradeWithMatcher`) on an abstract `SvmState`: compose `op23_matcher_p1_pre_cpi`,
    execute `CpiPolicy` matcher CPI, validate matcher return header, and set up `w5` for `settleMatcherOffersLoop`. -/
theorem op23_matcher_p1_phase1
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {s sPost : SvmState}
    (hPol : CpiPolicy progId hCpi)
    (hCpiW : s.cpiHandler = hCpi) (hSpW : s.stackSp = STACK_MEM_HI)
    (hWf : TxSlotsWellFormed s ACC_MEM_LO)
    (hAllLo : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix', pid) s →
      ∀ a, UserSecurity.AccInTx n acc0 s a → ACC_MEM_LO.toNat ≤ a.toNat)
    (hReachNe : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix', pid) s →
      ∀ i j a b, i < n.toNat → j < n.toNat → i ≠ j →
        UserSecurity.CursorReachableN acc0 s i a → UserSecurity.CursorReachableN acc0 s j b → a ≠ b)
    (hPidEqOf : ∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix', pid) s →
      0 < n.toNat → LeanSVM.Verify.readPubkey s pid = progId)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO s = .ok () sPost) :
    ∃ (n : UInt64) (dex takerPfl lpPfl matcherProg matcherCtx : AccountView)
      (ixS : LeanSVM.ByteSlice) (pid kU mktArr ctxBuf argsBuf mcLen : Ptr)
      (mkts : List AccountView) (w5 : SvmState),
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, dex, ixS, pid) s ∧
      UserSecurity.CursorReachableN dex s 0 dex ∧ UserSecurity.CursorReachableN dex s 1 takerPfl ∧
      UserSecurity.CursorReachableN dex s 3 lpPfl ∧ UserSecurity.CursorReachableN dex s 5 matcherCtx ∧
      6 + kU.toNat ≤ n.toNat ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem takerPfl = ABI.nonDupMarker ∧
      s.mem lpPfl = ABI.nonDupMarker ∧ s.mem matcherCtx = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO ∧
      s.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr takerPfl) ≠ LeanSVM.Verify.readPubkey s (AccountView.keyPtr lpPfl) ∧
      LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ≠ LeanSVM.Verify.readPubkey s pid ∧
      LeanSVM.Verify.readPubkey s (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey s (AccountView.keyPtr matcherProg) ∧
      mcLen = s.readU64 (matcherCtx + ABI.accDataLenOffset) ∧
      kU.toNat ≤ MAX_LEGS.toNat ∧ mkts.length = kU.toNat ∧
      (∀ m ∈ mkts, (∃ st, 6 ≤ st ∧ st < n.toNat ∧ UserSecurity.CursorReachableN dex s st m) ∧
        s.mem m = ABI.nonDupMarker ∧ s.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
        s.readU32 (AccountView.dataPtr m) = MAGIC_MARKET) ∧
      (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 ∧
      (AccountView.dataPtr takerPfl).toNat + PflOff.size.toNat < 2 ^ 64 ∧
      (AccountView.dataPtr lpPfl).toNat + PflOff.size.toNat < 2 ^ 64 ∧
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr dex).toNat ∧
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr takerPfl).toNat ∧
      ACC_MEM_LO.toNat ≤ (AccountView.dataPtr lpPfl).toNat ∧
      argsBuf.toNat + 40 ≤ ctxBuf.toNat ∧ ctxBuf.toNat + 40 ≤ mktArr.toNat ∧ mktArr.toNat + 64 ≤ STACK_MEM_HI.toNat ∧
      8 * 3200 ≤ w5.stackSp.toNat ∧ w5.stackSp.toNat ≤ ctxBuf.toNat ∧
      w5.readU64 (ctxBuf + 8) = mktArr ∧ w5.readU64 (ctxBuf + 24) = kU ∧ w5.readU64 (ctxBuf + 32) = argsBuf ∧
      (∀ (l : Nat) (hl : l < mkts.length), w5.readU64 (mktArr + UInt64.ofNat l * 8) = mkts[l]'hl) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) → w5.mem x = s.mem x) ∧
      Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0 w5 = .ok () sPost := by
  have hMatcherLaw := ChainBridge.cpiPolicy_implies_agaveMatcherCpiLaw progId hCpi hPol
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  obtain ⟨n, dex, takerPfl, lpPfl, matcherProg, matcherCtx, afterMkts, ixS, pid, kU, preSeq, mktArr, reqBuf, ctxBuf, mcLen, mkts, sPrep,
    h0, hCR0, hCR1, hCR3, hCR4, hCR5, hAfReach, hk1, hk8, hn6k, ndDex, ndTp, ndLp, ndMp, ndMc,
    hDexLen, hTpLen, hLpLen, hTpMag, hLpMag, hTpNeLpK, hMpNePid, hMcOwnMp, hmcLen, hMktsLenK, hMktsValid,
    hCtxLo, hCtxReq, hReqMkt, hMktHi, hPrepCpi, hPrepSp, hPrepReq, hPrepAccS, hPrepArr, kPrep⟩ :=
    op23_matcher_p1_pre_cpi hCpiW hSpW hWf hAllLo hCall
  have hRD : UserSecurity.AccInTx n dex s dex := ⟨0, by omega, hCR0⟩
  have hRTp : UserSecurity.AccInTx n dex s takerPfl := ⟨1, by omega, hCR1⟩
  have hRLp : UserSecurity.AccInTx n dex s lpPfl := ⟨3, by omega, hCR3⟩
  have hRMp : UserSecurity.AccInTx n dex s matcherProg := ⟨4, by omega, hCR4⟩
  have hRMc : UserSecurity.AccInTx n dex s matcherCtx := ⟨5, by omega, hCR5⟩
  have hPidEq := hPidEqOf n dex ixS pid h0 (by omega)
  have ⟨hDLo, hDHi⟩ := (hWf n dex ixS pid h0).1 dex hRD ndDex
  have ⟨hTpLo, hTpHi⟩ := (hWf n dex ixS pid h0).1 takerPfl hRTp ndTp
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ixS pid h0).1 lpPfl hRLp ndLp
  have ⟨hMpLo, hMpHi⟩ := (hWf n dex ixS pid h0).1 matcherProg hRMp ndMp
  have ⟨hMcLo, hMcHi⟩ := (hWf n dex ixS pid h0).1 matcherCtx hRMc ndMc
  have hKeyU_eq : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 < 2 ^ 64 →
      UserSecurity.readPubkey sPrep p = UserSecurity.readPubkey s p := fun p hLo hHi => by
    have hL := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sPrep) (s2 := s) hLo (Nat.le_of_lt hHi) fun x hx _ => hPrepAccS x hx
    unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at hL
    have h0' := congrArg Pubkey.w0 hL; have h1' := congrArg Pubkey.w1 hL; have h2' := congrArg Pubkey.w2 hL; have h3' := congrArg Pubkey.w3 hL
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3']
  have hUserNeOfLean : ∀ {s1 : SvmState} {p1 p2 : Ptr},
      LeanSVM.Verify.readPubkey s1 p1 ≠ LeanSVM.Verify.readPubkey s1 p2 → UserSecurity.readPubkey s1 p1 ≠ UserSecurity.readPubkey s1 p2 := fun hNe hEq => hNe (by
    unfold LeanSVM.Verify.readPubkey; unfold UserSecurity.readPubkey at hEq
    have h0' := congrArg UserSecurity.Pubkey.w0 hEq; have h1' := congrArg UserSecurity.Pubkey.w1 hEq
    have h2' := congrArg UserSecurity.Pubkey.w2 hEq; have h3' := congrArg UserSecurity.Pubkey.w3 hEq
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3'])
  have hMpKP := ChainOpSplSwaps.keyPtr_toNat (a := matcherProg) (by omega)
  have hMcOP := ChainOpSplSwaps.ownerPtr_toNat (a := matcherCtx) (by omega)
  have hPrepOwnMp : UserSecurity.readPubkey sPrep (AccountView.ownerPtr matcherCtx) = UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherProg) := by
    have h1 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sPrep) (s2 := s) (by rw [hMcOP]; omega) (by rw [hMcOP]; omega) fun x hx _ => hPrepAccS x hx
    have h2 := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := sPrep) (s2 := s) (by rw [hMpKP]; omega) (by rw [hMpKP]; omega) fun x hx _ => hPrepAccS x hx
    have hEqL : LeanSVM.Verify.readPubkey sPrep (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey sPrep (AccountView.keyPtr matcherProg) :=
      h1.trans (hMcOwnMp.trans h2.symm)
    unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at hEqL
    have h0' := congrArg Pubkey.w0 hEqL; have h1' := congrArg Pubkey.w1 hEqL; have h2' := congrArg Pubkey.w2 hEqL; have h3' := congrArg Pubkey.w3 hEqL
    dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3']
  have hPrepMpNe : UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherProg) ≠ ⟨progId.w0, progId.w1, progId.w2, progId.w3⟩ := by
    rw [hKeyU_eq _ (by rw [hMpKP]; omega) (by rw [hMpKP]; omega)]
    have hPidU : UserSecurity.readPubkey s pid = ⟨progId.w0, progId.w1, progId.w2, progId.w3⟩ := by
      unfold UserSecurity.readPubkey; unfold LeanSVM.Verify.readPubkey at hPidEq
      have h0' := congrArg Pubkey.w0 hPidEq; have h1' := congrArg Pubkey.w1 hPidEq; have h2' := congrArg Pubkey.w2 hPidEq; have h3' := congrArg Pubkey.w3 hPidEq
      dsimp only at h0' h1' h2' h3'; rw [h0', h1', h2', h3']
    rw [← hPidU]; exact hUserNeOfLean hMpNePid
  have hPrepMcLen : sPrep.readU64 (matcherCtx + ABI.accDataLenOffset) = mcLen := by
    have hP80 := u64_add_nw (a := matcherCtx) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
    exact (readU64_eq_of_memEqRange (by rw [hP80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun x hx => hPrepAccS x (by unfold inSpan at hx; rw [hP80] at hx; omega)).trans hmcLen.symm
  have hPmMask : (((32 + kU * 48) <<< 8) ||| 3) &&& 3 = 3 ∧ (((32 + kU * 48) <<< 8) ||| 1) &&& 3 = 1 := by
    have hkC : kU.toNat = 1 ∨ kU.toNat = 2 ∨ kU.toNat = 3 ∨ kU.toNat = 4 ∨ kU.toNat = 5 ∨ kU.toNat = 6 ∨ kU.toNat = 7 ∨ kU.toNat = 8 := by have : MAX_LEGS.toNat = 8 := rfl; omega
    rcases hkC with h | h | h | h | h | h | h | h
    · rw [show kU = 1 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 2 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 3 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 4 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 5 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 6 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 7 from UInt64.toNat_inj.mp h]; decide
    · rw [show kU = 8 from UInt64.toNat_inj.mp h]; decide
  have hLawUse : ∀ (ea lp pm : UInt64) (sCpi : SvmState),
      (pm &&& 3 = 1 ∨ (pm &&& 3 = 3 ∧ UserSecurity.ACC_MEM_LO.toNat ≤ (AccountView.keyPtr ea).toNat ∧ (AccountView.keyPtr ea).toNat + 32 ≤ 2 ^ 64 ∧
        UserSecurity.ACC_MEM_LO.toNat ≤ (AccountView.keyPtr lp).toNat ∧ (AccountView.keyPtr lp).toNat + 32 ≤ 2 ^ 64 ∧
        UserSecurity.readPubkey sPrep (AccountView.keyPtr ea) ≠ UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherCtx) ∧
        UserSecurity.readPubkey sPrep (AccountView.keyPtr lp) ≠ UserSecurity.readPubkey sPrep (AccountView.keyPtr matcherCtx))) →
      Program.cpiCallMatcher matcherProg matcherCtx ea lp reqBuf pm sPrep = .ok () sCpi →
      sCpi.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat - 256 ≤ sCpi.stackSp.toNat ∧
      (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sCpi.mem x = sPrep.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) → sCpi.mem x = sPrep.mem x) := fun ea lp pm sCpi hPm hC => by
    have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl; have hSHiEq : UserSecurity.STACK_MEM_HI.toNat = STACK_MEM_HI.toNat := rfl
    have ⟨_, hLe, hDr, hStk, hAcc⟩ := hMatcherLaw matcherProg matcherCtx ea lp reqBuf pm sPrep sCpi
      hPrepCpi (by rw [hPrepSp]; omega) (by rw [hPrepSp, hSHiEq]; omega)
      (by rw [hPrepSp]; omega) hPrepReq hPm
      (by rw [hLoEq, hMpKP]; omega) (by rw [hMpKP]; omega) (by rw [hLoEq]; exact hMcLo) (by rw [hPrepMcLen, hmcLen]; exact hMcHi)
      hPrepMpNe hPrepOwnMp hC
    rw [hPrepSp] at hLe hDr hStk
    exact ⟨hLe, hDr, hStk, fun x hx hNot => hAcc x (by rw [hLoEq]; exact hx) fun dlen hd => by rw [hPrepMcLen] at hd; subst hd; exact hNot⟩
  obtain ⟨sCpi, hCpiSpLe, hCpiSpDr, hCpiStk, hCpiAcc, kCpi⟩ : ∃ sCpi, sCpi.stackSp.toNat ≤ ctxBuf.toNat ∧ ctxBuf.toNat - 256 ≤ sCpi.stackSp.toNat ∧
      (∀ x, ctxBuf.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → sCpi.mem x = sPrep.mem x) ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) → sCpi.mem x = sPrep.mem x) ∧
      (do
        Program.validateMatcherHeader (AccountView.dataPtr matcherCtx) (preSeq + 1)
        let trailCnt := if n > 6 + kU then n - (6 + kU) else 0
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid; storeU64 freshCtx 8 mktArr; storeU64 freshCtx 16 kU; storeU64 freshCtx 24 afterMkts; storeU64 freshCtx 32 trailCnt
        let argsBuf ← stackAlloc 40
        storeU64 argsBuf 32 freshCtx
        storeU64 ctxBuf 0 ixS.ptr; storeU64 ctxBuf 8 mktArr; storeU64 ctxBuf 16 (AccountView.dataPtr matcherCtx); storeU64 ctxBuf 24 kU; storeU64 ctxBuf 32 argsBuf
        Program.settleMatcherOffersLoop (AccountView.dataPtr dex) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ctxBuf 0) sCpi = .ok () sPost := by
    rcases ite_ok_elim kPrep with ⟨hge, hBr⟩ | ⟨_, hBr⟩
    · have h7k : (7 + kU).toNat = 7 + kU.toNat := u64_add_nw (a := 7) (b := kU) (by have : (7 : UInt64).toNat = 7 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hgeN : 7 + kU.toNat ≤ n.toNat := by have := UInt64.le_iff_toNat_le.mp hge; rw [h7k] at this; exact this
      obtain ⟨eb, q1, hq1, kq1⟩ := bind_ok_elim hBr
      have ⟨heb, hsq1⟩ : eb = sPrep.mem afterMkts ∧ q1 = sPrep := by unfold rawLoadU8 at hq1; cases hq1; exact ⟨rfl, rfl⟩
      subst q1
      obtain ⟨_, q2, hq2, kq2⟩ := bind_ok_elim kq1; have ⟨hebEq, _⟩ := UserSecurity.require_ok_elim hq2; subst q2
      have hAfIn : UserSecurity.AccInTx n dex s afterMkts := ⟨6 + kU.toNat, by omega, hAfReach⟩
      have hNdAf : s.mem afterMkts = ABI.nonDupMarker := (hPrepAccS afterMkts (hAllLo n dex ixS pid h0 afterMkts hAfIn)).symm.trans (by rw [← heb]; exact beq_iff_eq.mp hebEq)
      have ⟨hAfLo, hAfHi⟩ := (hWf n dex ixS pid h0).1 afterMkts hAfIn hNdAf
      have hAfKeyNe := hUserNeOfLean ((hWf n dex ixS pid h0).2 afterMkts matcherCtx hAfIn hRMc hNdAf ndMc (hReachNe n dex ixS pid h0 (6 + kU.toNat) 5 afterMkts matcherCtx (by omega) (by omega) (by omega) hAfReach hCR5)).1
      have hLpKeyNe := hUserNeOfLean ((hWf n dex ixS pid h0).2 lpPfl matcherCtx hRLp hRMc ndLp ndMc (hReachNe n dex ixS pid h0 3 5 lpPfl matcherCtx (by omega) (by omega) (by decide) hCR3 hCR5)).1
      have hAfKP := ChainOpSplSwaps.keyPtr_toNat (a := afterMkts) (by omega); have hLpKP := ChainOpSplSwaps.keyPtr_toNat (a := lpPfl) (by omega); have hMcKP := ChainOpSplSwaps.keyPtr_toNat (a := matcherCtx) (by omega)
      have hLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
      obtain ⟨_, sCpi, hCpi, kCpi⟩ := bind_ok_elim kq2
      have ⟨a, b, c', d⟩ := hLawUse afterMkts lpPfl _ sCpi (Or.inr ⟨hPmMask.1, by rw [hLoEq, hAfKP]; omega, by rw [hAfKP]; omega, by rw [hLoEq, hLpKP]; omega, by rw [hLpKP]; omega,
        by rw [hKeyU_eq _ (by rw [hAfKP]; omega) (by rw [hAfKP]; omega), hKeyU_eq _ (by rw [hMcKP]; omega) (by rw [hMcKP]; omega)]; exact hAfKeyNe,
        by rw [hKeyU_eq _ (by rw [hLpKP]; omega) (by rw [hLpKP]; omega), hKeyU_eq _ (by rw [hMcKP]; omega) (by rw [hMcKP]; omega)]; exact hLpKeyNe⟩) hCpi
      exact ⟨sCpi, a, b, c', d, kCpi⟩
    · obtain ⟨_, sCpi, hCpi, kCpi⟩ := bind_ok_elim hBr
      have ⟨a, b, c', d⟩ := hLawUse 0 0 _ sCpi (Or.inl hPmMask.2) hCpi; exact ⟨sCpi, a, b, c', d, kCpi⟩
  obtain ⟨argsBuf, w5, hArgsCtx, hW5SpLo, hW5SpHi, hW5Rd8, hW5Rd24, hW5Rd32, hW5Arr, hW5Acc, kw5⟩ :=
    op23_matcher_p1_post_cpi hk8 hMktsLenK (by omega) hMktHi hCtxLo hCpiSpLe hCpiSpDr hCpiStk hPrepArr kCpi
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDexLen] at hDHi; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hTpNW : (AccountView.dataPtr takerPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hTpLen] at hTpHi; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  have hLpNW : (AccountView.dataPtr lpPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hLpLen] at hLpHi; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  exact ⟨n, dex, takerPfl, lpPfl, matcherProg, matcherCtx, ixS, pid, kU, mktArr, ctxBuf, argsBuf, mcLen, mkts, w5,
    h0, hCR0, hCR1, hCR3, hCR5, hn6k, ndDex, ndTp, ndLp, ndMc, hDexLen, hTpLen, hLpLen, hTpMag, hLpMag,
    hTpNeLpK, hMpNePid, hMcOwnMp, hmcLen, hk8, hMktsLenK, hMktsValid, hDNW, hTpNW, hLpNW,
    by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; omega,
    by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; omega,
    by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; omega,
    hArgsCtx, by omega, hMktHi, hW5SpLo, hW5SpHi,
    hW5Rd8, hW5Rd24, hW5Rd32, hW5Arr,
    fun x hxLo hNMc => (hW5Acc x hxLo).trans ((hCpiAcc x hxLo hNMc).trans (hPrepAccS x hxLo)), kw5⟩

/-- Generic cpiHandler-swap invariance for `parseIxOnly`, `CursorReachableN`, and `TxSlotsWellFormed`. -/
private theorem txSlotsWellFormed_cpi_swap (s0 : SvmState) (hCpi : VerifyCpiHandler)
    (hWf : TxSlotsWellFormed s0 ACC_MEM_LO) :
    let sW : SvmState := { s0 with cpiHandler := hCpi }
    (∀ r, Input.parseIxOnly ACC_MEM_LO sW = .ok r sW → Input.parseIxOnly ACC_MEM_LO s0 = .ok r s0) ∧
    (∀ acc0 m a, UserSecurity.CursorReachableN acc0 sW m a → UserSecurity.CursorReachableN acc0 s0 m a) ∧
    TxSlotsWellFormed sW ACC_MEM_LO := by
  have hSwapDef : ({ { s0 with cpiHandler := hCpi } with cpiHandler := s0.cpiHandler } : SvmState) = s0 := by
    cases s0; rfl
  have hParseSwap : ∀ r, Input.parseIxOnly ACC_MEM_LO { s0 with cpiHandler := hCpi } = .ok r { s0 with cpiHandler := hCpi } →
      Input.parseIxOnly ACC_MEM_LO s0 = .ok r s0 := fun r h => by
    have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 s0.cpiHandler { s0 with cpiHandler := hCpi } _ r h
    rwa [hSwapDef] at h1
  have hNCSwap : ∀ a r, AccountView.nextCursor a { s0 with cpiHandler := hCpi } = .ok r { s0 with cpiHandler := hCpi } →
      AccountView.nextCursor a s0 = .ok r s0 := fun a r h => by
    have h1 := (ChainOpSwap.cfs_nextCursor (R := fun _ => False) a).1 s0.cpiHandler { s0 with cpiHandler := hCpi } _ r h
    rwa [hSwapDef] at h1
  have hReachSwap : ∀ acc0 m a, UserSecurity.CursorReachableN acc0 { s0 with cpiHandler := hCpi } m a →
      UserSecurity.CursorReachableN acc0 s0 m a := fun acc0 m a h => by
    induction h with | zero => exact .zero | next _ hnc ih => exact .next ih (hNCSwap _ _ hnc)
  refine ⟨hParseSwap, hReachSwap, fun n acc0 ix' pid h0W => ?_⟩
  have ⟨h1, h2⟩ := hWf n acc0 ix' pid (hParseSwap _ h0W)
  exact ⟨fun a ⟨m, hm, hr⟩ hnd => h1 a ⟨m, hm, hReachSwap _ _ _ hr⟩ hnd,
    fun a b ⟨m1, hm1, hr1⟩ ⟨m2, hm2, hr2⟩ hnd1 hnd2 hne =>
      h2 a b ⟨m1, hm1, hReachSwap _ _ _ hr1⟩ ⟨m2, hm2, hReachSwap _ _ _ hr2⟩ hnd1 hnd2 hne⟩

/-- Helper: lift `TxSlotsWellFormed`, `AccInTx` lower bound, cursor distinctness, and `progId` to `serializeTxWithCpi`. -/
theorem op23_matcher_p1_sW_hyps
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix) :
    let sPre := serializeTx c metas signers ix progId
    let sW := serializeTxWithCpi c metas signers ix progId hCpi
    (∀ r, Input.parseIxOnly ACC_MEM_LO sW = .ok r sW → Input.parseIxOnly ACC_MEM_LO sPre = .ok r sPre) ∧
    (∀ acc0 m a, UserSecurity.CursorReachableN acc0 sW m a → UserSecurity.CursorReachableN acc0 sPre m a) ∧
    TxSlotsWellFormed sW ACC_MEM_LO ∧
    (∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO sW = .ok (n, acc0, ix', pid) sW →
      ∀ a, UserSecurity.AccInTx n acc0 sW a → ACC_MEM_LO.toNat ≤ a.toNat) ∧
    (∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO sW = .ok (n, acc0, ix', pid) sW →
      ∀ i j a b, i < n.toNat → j < n.toNat → i ≠ j →
        UserSecurity.CursorReachableN acc0 sW i a → UserSecurity.CursorReachableN acc0 sW j b → a ≠ b) ∧
    (∀ n acc0 ix' pid, Input.parseIxOnly ACC_MEM_LO sW = .ok (n, acc0, ix', pid) sW →
      0 < n.toNat → LeanSVM.Verify.readPubkey sW pid = progId) := by
  have ⟨hParseSwap, hReachSwap, hWfW⟩ :=
    txSlotsWellFormed_cpi_swap (serializeTx c metas signers ix progId) hCpi
      (serializeTx_txSlotsWellFormed c metas signers ix progId hB)
  refine ⟨hParseSwap, hReachSwap, hWfW, fun n acc0 ix' pid h0W a ⟨m, hm, hr⟩ => ?_,
    fun n acc0 ix' pid h0W i j a b hi hj hne hr1 hr2 => cursorReachable_ptr_ne hB (hParseSwap _ h0W) hi hj hne (hReachSwap _ _ _ hr1) (hReachSwap _ _ _ hr2),
    fun n acc0 ix' pid h0W hn => ?_⟩
  · obtain ⟨idx, hidx, rfl, _, _⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB (hParseSwap _ h0W) ⟨m, hm, hReachSwap _ _ _ hr⟩
    have hOffLe : ∀ (specs : List SerializedAccSpec) (l : Nat), l < specs.length → accOffsetNat specs l ≤ totalAccsBytes specs := by
      intro specs; induction specs with | nil => intro _ h; cases h | cons _ rest ih => intro l hl; cases l with | zero => exact Nat.zero_le _ | succ l' => exact Nat.add_le_add_left (ih l' (Nat.lt_of_succ_lt_succ hl)) _
    have hLe := hOffLe (txAccSpecs c metas signers) idx (by rw [txAccSpecs_length]; exact hidx)
    have hNoW := hB.2.2; unfold accPtr
    have h1 := u64_add_nw (a := ACC_MEM_LO) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)
    have h2 := u64_add_ofNat_toNat_noWrap (a := ACC_MEM_LO + 8) (k := accOffsetNat (txAccSpecs c metas signers) idx) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; have : ACC_MEM_LO.toNat = 0x400000000 := rfl; omega)
    omega
  · obtain ⟨_, _, _, hPid, _⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB (hParseSwap _ h0W) ⟨0, hn, .zero⟩
    exact hPid

/-- Helper: `ValidLayout2` + key disjointness for all markets `m ∈ mkts` in Op 23. -/
theorem op23_matcher_p1_mktsOk
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {dex takerPfl lpPfl : AccountView} {mkts : List AccountView}
    {jd jtp jlp : Nat} (hjd : jd < metas.length) (hjtp : jtp < metas.length) (hjlp : jlp < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndTp : ((txAccSpecs c metas signers)[jtp]'(by rw [txAccSpecs_length]; exact hjtp)).isDup = false)
    (hndLp : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false)
    (hDEq : dex = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
    (hTpEq : takerPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtp)
    (hLpEq : lpPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hTpSz : (c.acctOrEmpty (metas[jtp]'hjtp).key).data.size = PflOff.size.toNat)
    (hLpSz : (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat)
    (hTpNeLp : jtp ≠ jlp)
    (hMktIdx : ∀ m ∈ mkts, ∃ (jm : Nat) (hjm : jm < metas.length)
      (_hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false),
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∧ (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat) :
    ∀ m ∈ mkts, UserSecurity.ValidLayout2 (AccountView.dataPtr dex) (AccountView.dataPtr m) (AccountView.dataPtr takerPfl) (AccountView.dataPtr lpPfl) ∧
      ACC_MEM_LO.toNat ≤ (AccountView.keyPtr m).toNat ∧ (AccountView.keyPtr m).toNat + 32 < 2 ^ 64 ∧
      (∀ x, inSpanNat (AccountView.keyPtr m) 32 x →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∧ ¬ inSpanNat (AccountView.dataPtr m) MktOff.size.toNat x ∧
        ¬ inSpanNat (AccountView.dataPtr takerPfl) PflOff.size.toNat x ∧ ¬ inSpanNat (AccountView.dataPtr lpPfl) PflOff.size.toNat x ∧
        ∀ m' ∈ mkts, ¬ inSpanNat (AccountView.dataPtr m') MktOff.size.toNat x) := fun m hm => by
  obtain ⟨jm, hjm, hndM, hMEq, hMSz⟩ := hMktIdx m hm
  have hNeDM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
  have hNeDT : jd ≠ jtp := fun h => by subst h; rw [hDSz] at hTpSz; exact absurd hTpSz (by decide)
  have hNeDL : jd ≠ jlp := fun h => by subst h; rw [hDSz] at hLpSz; exact absurd hLpSz (by decide)
  have hNeMT : jm ≠ jtp := fun h => by subst h; rw [hMSz] at hTpSz; exact absurd hTpSz (by decide)
  have hNeML : jm ≠ jlp := fun h => by subst h; rw [hMSz] at hLpSz; exact absurd hLpSz (by decide)
  have hL2 := slot_to_valid_layout2 (progId := progId) hB hjd hjm hjtp hjlp hNeDM hNeDT hNeDL hNeMT hNeML hTpNeLp hndD hndM hndTp hndLp hDSz hMSz hTpSz hLpSz
  have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
  have hMK := ChainOpSplSwaps.keyPtr_toNat (a := m) (by rw [hMEq]; have := hIm.2.1; omega)
  have hNotInD : ∀ (j2 : Nat) (hj2 : j2 < metas.length) (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false)
      {sz2 : Nat} (hSz2 : (c.acctOrEmpty (metas[j2]'hj2).key).data.size = sz2),
      ∀ x, inSpanNat (AccountView.keyPtr m) 32 x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)) sz2 x := fun j2 hj2 hnd2 {sz2} hSz2 x hx => by
    by_cases heq : jm = j2
    · subst heq; rw [hMEq] at hx hMK
      have hMD := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (by have := hIm.2.1; omega)
      intro hd; unfold inSpanNat at hx hd; rw [hMK] at hx; rw [hMD] at hd; omega
    · have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm) (88 + (c.acctOrEmpty (metas[jm]'hjm).key).data.size) x := by
        unfold inSpanNat at hx ⊢; rw [hMK, hMEq] at hx; omega
      exact not_in_other_slot_data (progId := progId) (szJ := sz2) hB hjm hj2 heq hndM hnd2 hxIn (by rw [hSz2]; omega)
  refine ⟨by rw [hDEq, hMEq, hTpEq, hLpEq]; exact hL2, by rw [hMK, hMEq]; have := hIm.1; omega, by rw [hMK, hMEq]; have := hIm.2.1; omega, fun x hx =>
    ⟨hDEq ▸ hNotInD jd hjd hndD hDSz x hx, hMEq ▸ hNotInD jm hjm hndM hMSz x hx,
     hTpEq ▸ hNotInD jtp hjtp hndTp hTpSz x hx, hLpEq ▸ hNotInD jlp hjlp hndLp hLpSz x hx,
     fun m' hm' => by obtain ⟨jm', hjm', hndM', hMEq', hMSz'⟩ := hMktIdx m' hm'; exact hMEq' ▸ hNotInD jm' hjm' hndM' hMSz' x hx⟩⟩

/-- Helper: per-slot branch of Op 23 (`handleTradeWithMatcher`) P1 frame. -/
private theorem op23_matcher_p1_slot_branch
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix)
    {n : UInt64} {dex takerPfl lpPfl matcherCtx : AccountView} {ixS : LeanSVM.ByteSlice} {pid mcLen : Ptr}
    {mkts : List AccountView} {w5 sPost : SvmState}
    {jd jtp jlp jmc j : Nat} (hjd : jd < metas.length) (hjtp : jtp < metas.length) (hjlp : jlp < metas.length) (hjmc : jmc < metas.length) (hj : j < metas.length)
    (hndD : ((txAccSpecs c metas signers)[jd]'(by rw [txAccSpecs_length]; exact hjd)).isDup = false)
    (hndTp : ((txAccSpecs c metas signers)[jtp]'(by rw [txAccSpecs_length]; exact hjtp)).isDup = false)
    (hndLp : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false)
    (hndMc : ((txAccSpecs c metas signers)[jmc]'(by rw [txAccSpecs_length]; exact hjmc)).isDup = false)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (h0 : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n, dex, ixS, pid) (serializeTx c metas signers ix progId))
    (hCR5 : UserSecurity.CursorReachableN dex (serializeTx c metas signers ix progId) 5 matcherCtx) (hn5 : 5 < n.toNat)
    (hDEq : dex = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)
    (hTpEq : takerPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtp)
    (hLpEq : lpPfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp)
    (hMcEq : matcherCtx = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jmc)
    (hDSz : (c.acctOrEmpty (metas[jd]'hjd).key).data.size = DexOff.size.toNat)
    (hTpSz : (c.acctOrEmpty (metas[jtp]'hjtp).key).data.size = PflOff.size.toNat)
    (hLpSz : (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat)
    (hMcLenEq : mcLen.toNat = (c.acctOrEmpty (metas[jmc]'hjmc).key).data.size)
    (hMktsValid : ∀ m ∈ mkts, (∃ st, 6 ≤ st ∧ st < n.toNat ∧ UserSecurity.CursorReachableN dex (serializeTx c metas signers ix progId) st m) ∧
      (serializeTx c metas signers ix progId).mem m = ABI.nonDupMarker ∧
      (serializeTx c metas signers ix progId).readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr m) = MAGIC_MARKET)
    (hMktIdx : ∀ m ∈ mkts, ∃ (jm : Nat) (hjm : jm < metas.length)
      (_hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false),
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∧ (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat)
    (hW5Pre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
      w5.mem x = (serializeTx c metas signers ix progId).mem x)
    (hPreW5 : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
      w5.mem x = (serializeTx c metas signers ix progId).mem x)
    (hLoopOut : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr takerPfl) PflOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr lpPfl) PflOff.size.toNat x →
      (∀ m ∈ mkts, ¬ inSpanNat (AccountView.dataPtr m) MktOff.size.toNat x) →
      sPost.mem x = w5.mem x)
    (hLoopLeg : ∀ (pData slotB : Ptr), (pData = AccountView.dataPtr takerPfl ∨ pData = AccountView.dataPtr lpPfl) →
      slotB.toNat < MAX_LEGS.toNat → w5.readU8 (Program.legPtrAt pData slotB + LegOff.active) ≠ 0 →
      (∀ m ∈ mkts, LeanSVM.Verify.readPubkey w5 (Program.legPtrAt pData slotB + LegOff.market) ≠ LeanSVM.Verify.readPubkey w5 (AccountView.keyPtr m)) →
      (∀ x, inSpanNat (Program.legPtrAt pData slotB) PflOff.legStride.toNat x → sPost.mem x = w5.mem x) ∧
      (∀ x, inSpanNat pData 4 x → sPost.mem x = w5.mem x))
    (hSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat) :
    let sPre := serializeTx c metas signers ix progId
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
    (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
    (j ≠ jtp → j ≠ jlp → ∀ x, inSpanNat (AccountView.dataPtr p) PflOff.size.toNat x → sPost.mem x = sPre.mem x) ∧
    (∀ (slotB : Nat), slotB < MAX_LEGS.toNat →
      sPre.readU8 (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB) + LegOff.active) ≠ 0 →
      (∀ m ∈ mkts, LeanSVM.Verify.readPubkey sPre (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB) + LegOff.market) ≠
        LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr m)) →
      (∀ x, inSpanNat (AccountView.dataPtr p) 4 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB)) PflOff.legStride.toNat x → sPost.mem x = sPre.mem x)) := by
  let sPre := serializeTx c metas signers ix progId
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
  have hNeD : j ≠ jd := fun h => by subst h; rw [hDSz] at hSz; exact absurd hSz (by decide)
  have hNotD : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
      ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x := fun x hx =>
    hDEq ▸ not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd hNeD hnd hndD hx (by rw [hDSz]; omega)
  have hNotM : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
      ∀ m ∈ mkts, ¬ inSpanNat (AccountView.dataPtr m) MktOff.size.toNat x := fun x hx m hm => by
    obtain ⟨jm, hjm, hndM, hMEq, hMSz⟩ := hMktIdx m hm
    have hNeM : j ≠ jm := fun h => by subst h; rw [hMSz] at hSz; exact absurd hSz (by decide)
    exact hMEq ▸ not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm hNeM hnd hndM hx (by rw [hMSz]; omega)
  have hHdr : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
      inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
    have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd hSz (slotB := 0) (by decide) (hx.elim Or.inl (fun h => Or.inr (Or.inl h)))
    have hNTp : ¬ inSpanNat (AccountView.dataPtr takerPfl) PflOff.size.toNat x := by
      by_cases heq : j = jtp
      · subst heq; exact hTpEq ▸ not_in_own_data_of_hdr (progId := progId) hB hj hnd hx
      · exact hTpEq ▸ not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjtp heq hnd hndTp hxIn (by rw [hTpSz]; omega)
    have hNLp : ¬ inSpanNat (AccountView.dataPtr lpPfl) PflOff.size.toNat x := by
      by_cases heq : j = jlp
      · subst heq; exact hLpEq ▸ not_in_own_data_of_hdr (progId := progId) hB hj hnd hx
      · exact hLpEq ▸ not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjlp heq hnd hndLp hxIn (by rw [hLpSz]; omega)
    exact (hLoopOut x hxLo (hNotD x hxIn) hNTp hNLp (hNotM x hxIn)).trans (hPreW5 x hxIn)
  have hOutData : j ≠ jtp → j ≠ jlp → ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) PflOff.size.toNat x →
      sPost.mem x = sPre.mem x := fun hNT hNL x hx => by
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hxIn : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x := by
      unfold inSpanNat at hx ⊢; rw [hDN] at hx; rw [hSz]; omega
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hxIn; omega
    exact (hLoopOut x hxLo (hNotD x hxIn)
      (hTpEq ▸ not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjtp hNT hnd hndTp hxIn (by rw [hTpSz]; omega))
      (hLpEq ▸ not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjlp hNL hnd hndLp hxIn (by rw [hLpSz]; omega))
      (hNotM x hxIn)).trans (hPreW5 x hxIn)
  refine ⟨fun x hx => hHdr x (Or.inl hx), fun x hx => hHdr x (Or.inr hx), hOutData, fun slotB hSlotB hActPre hMkNePre => ?_⟩
  have hSlU : (UInt64.ofNat slotB).toNat < MAX_LEGS.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]; exact hSlotB
  by_cases hInPair : j = jtp ∨ j = jlp
  · have hPEq : AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = AccountView.dataPtr takerPfl ∨
        AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) = AccountView.dataPtr lpPfl :=
      hInPair.elim (fun h => Or.inl (by rw [h, hTpEq])) (fun h => Or.inr (by rw [h, hLpEq]))
    have hLegPreW5 : ∀ y, inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) PflOff.legStride.toNat y →
        w5.mem y = sPre.mem y := fun y hy =>
      hPreW5 y (pfl_prot_in_slot (progId := progId) hB hj hnd hSz hSlotB (Or.inr (Or.inr (Or.inr hy)))).2
    have hMagPreW5 : ∀ y, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 y →
        w5.mem y = sPre.mem y := fun y hy =>
      hPreW5 y (pfl_prot_in_slot (progId := progId) hB hj hnd hSz hSlotB (Or.inr (Or.inr (Or.inl hy)))).2
    have hActW5 : w5.readU8 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.active) ≠ 0 := by
      change w5.mem _ ≠ 0; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0,
        hLegPreW5 _ ⟨Nat.le_refl _, by have : PflOff.legStride.toNat = 104 := rfl; omega⟩]
      change sPre.mem _ ≠ 0 at hActPre; rw [show LegOff.active = (0 : UInt64) from rfl, u64_add_0] at hActPre; exact hActPre
    have hPNWj : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega), ← hSz]; have := hIj.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hLpNj := legPtrAt_toNat hPNWj hSlU; have hLpHij := legPtrAt_nw hPNWj hSlU
    have hMkOffj := u64_add_nw (a := Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB)) (b := LegOff.market)
      (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
    have hMkNeW5 : ∀ m ∈ mkts, LeanSVM.Verify.readPubkey w5 (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.market) ≠
        LeanSVM.Verify.readPubkey w5 (AccountView.keyPtr m) := fun m hm => by
      obtain ⟨jm, hjm, hndM, hMEq, _⟩ := hMktIdx m hm
      have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
      have hMK := ChainOpSplSwaps.keyPtr_toNat (a := m) (by rw [hMEq]; have := hIm.2.1; omega)
      have h1' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := w5) (s2 := sPre)
        (by rw [hMkOffj, hLpNj, dataPtr_toNat_of_lt (by have := hIj.2.1; omega)]; unfold legByteOff; have := hIj.1; omega)
        (by rw [hMkOffj]; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
        fun y _ hy => hLegPreW5 y ⟨by unfold inSpanNat at hy; rw [hMkOffj] at hy; omega, by unfold inSpanNat at hy; rw [hMkOffj] at hy; have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega⟩
      have h2' := ChainOpSplSwaps.readPubkey_eq_of_mem_agree (s1 := w5) (s2 := sPre)
        (by rw [hMK, hMEq]; have := hIm.1; omega) (by rw [hMK, hMEq]; have := hIm.2.1; omega) fun y hyLo hy => by
          have ⟨⟨st, hSt6, hStLt, hStR⟩, _, _, _⟩ := hMktsValid m hm
          have hNeMcM : jm ≠ jmc := fun h => by
            subst h; exact cursorReachable_ptr_ne hB h0 hStLt hn5 (by omega) hStR hCR5 (hMEq.trans hMcEq.symm)
          have hNMc : ¬ (matcherCtx.toNat + 72 ≤ y.toNat ∧ y.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun h => by
            have hD := slot_disj_span_of_ne (progId := progId) hB hjm hjmc hNeMcM hndM hndMc
            rw [hMcEq, hMcLenEq] at h; unfold inSpanNat at hy; rw [hMK, hMEq] at hy; rcases hD with d | d <;> omega
          exact hW5Pre y hyLo hNMc
      rw [h1', h2']; exact hMkNePre m hm
    have hRes := hLoopLeg _ (UInt64.ofNat slotB) hPEq hSlU hActW5 hMkNeW5
    exact ⟨fun x hx => (hRes.2 x hx).trans (hMagPreW5 x hx), fun x hx => (hRes.1 x hx).trans (hLegPreW5 x hx)⟩
  · have hNT : j ≠ jtp := fun h => hInPair (Or.inl h)
    have hNL : j ≠ jlp := fun h => hInPair (Or.inr h)
    have hPNWj : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIj.2.1; omega), ← hSz]; have := hIj.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hLpNj := legPtrAt_toNat hPNWj hSlU
    exact ⟨fun x hx => hOutData hNT hNL x ⟨hx.1, by have := hx.2; have : PflOff.size.toNat = 976 := rfl; omega⟩,
      fun x hx => hOutData hNT hNL x ⟨by unfold inSpanNat at hx; rw [hLpNj] at hx; unfold legByteOff at hx; omega,
        by unfold inSpanNat at hx; rw [hLpNj] at hx; unfold legByteOff at hx; rw [show PflOff.legStride.toNat = 104 from rfl] at hx; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega⟩⟩

/-- O(1) field-invariance of `serializeTxWithCpi` vs `serializeTx` (abstracting `serializeTx` so Lean never reduces it). -/
theorem serializeTxWithCpi_fields (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    (serializeTxWithCpi c metas signers ix progId hCpi).mem = (serializeTx c metas signers ix progId).mem ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).stackSp = (serializeTx c metas signers ix progId).stackSp ∧
    (serializeTxWithCpi c metas signers ix progId hCpi).cpiHandler = hCpi ∧
    (∀ a, (serializeTxWithCpi c metas signers ix progId hCpi).readU8 a = (serializeTx c metas signers ix progId).readU8 a) ∧
    (∀ a, (serializeTxWithCpi c metas signers ix progId hCpi).readU32 a = (serializeTx c metas signers ix progId).readU32 a) ∧
    (∀ a, (serializeTxWithCpi c metas signers ix progId hCpi).readU64 a = (serializeTx c metas signers ix progId).readU64 a) ∧
    (∀ a, LeanSVM.Verify.readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) a =
          LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) a) := by
  unfold serializeTxWithCpi
  generalize serializeTx c metas signers ix progId = s0
  exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- **Op 23 (`handleTradeWithMatcher`) P1 other-leg & closed-portfolio frame** under ANY external matcher `hCpi`
    satisfying `CpiPolicy progId hCpi`! -/
private theorem op23_matcher_p1_frame
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicy progId hCpi)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    let sPre := serializeTx c metas signers ix progId
    ∃ (jtp jlp : Nat) (hjtp : jtp < metas.length) (hjlp : jlp < metas.length)
      (hndTp : ((txAccSpecs c metas signers)[jtp]'(by rw [txAccSpecs_length]; exact hjtp)).isDup = false)
      (hndLp : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false)
      (mkts : List AccountView),
      (∀ m ∈ mkts, ∃ (jm : Nat) (hjm : jm < metas.length)
        (_hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false),
        m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∧
        (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat) ∧
      (c.acctOrEmpty (metas[jtp]'hjtp).key).data.size = PflOff.size.toNat ∧
      (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat ∧
      sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jtp)) = MAGIC_PORTFOLIO ∧
      sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp)) = MAGIC_PORTFOLIO ∧
      (∀ (j : Nat) (hj : j < metas.length)
        (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
        (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat →
        let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
        (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
        (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
        (j ≠ jtp → j ≠ jlp → ∀ x, inSpanNat (AccountView.dataPtr p) PflOff.size.toNat x → sPost.mem x = sPre.mem x) ∧
        (∀ (slotB : Nat), slotB < MAX_LEGS.toNat →
          sPre.readU8 (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB) + LegOff.active) ≠ 0 →
          (∀ m ∈ mkts, LeanSVM.Verify.readPubkey sPre (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB) + LegOff.market) ≠
            LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr m)) →
          (∀ x, inSpanNat (AccountView.dataPtr p) 4 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (Program.legPtrAt (AccountView.dataPtr p) (UInt64.ofNat slotB)) PflOff.legStride.toNat x → sPost.mem x = sPre.mem x))) := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have ⟨hSwMem, hSwSp0, hSwCpi, _, hSw32, hSw64, hSwPk⟩ := serializeTxWithCpi_fields c metas signers ix progId hCpi
  have hSwSp : (serializeTxWithCpi c metas signers ix progId hCpi).stackSp = STACK_MEM_HI := hSwSp0.trans hRes.1
  have ⟨hParseSwap, hReachSwap, hWfW, hAllLoW, hReachNeW, hPidEqOfW⟩ := op23_matcher_p1_sW_hyps (progId := progId) (hCpi := hCpi) hB
  obtain ⟨n, dex, takerPfl, lpPfl, matcherProg, matcherCtx, ixS, pid, kU, mktArr, ctxBuf, argsBuf, mcLen, mkts, w5,
    h0W, hCR0W, hCR1W, hCR3W, hCR5W, hn6k, ndDexW, ndTpW, ndLpW, ndMcW, hDexLenW, hTpLenW, hLpLenW, hTpMagW, hLpMagW,
    hTpNeLpKW, hMpNePidW, hMcOwnMpW, hmcLenW, hk8, hMktsLenK, hMktsValidW, hDNW, hTpNW, hLpNW,
    hDLoD, hTpLoD, hLpLoD, hArgsCtx, hCtxMkt, hMktHi, hW5SpLo, hW5SpHi,
    hW5Rd8, hW5Rd24, hW5Rd32, hW5Arr, hW5PreW, kw5⟩ :=
    op23_matcher_p1_phase1 (s := serializeTxWithCpi c metas signers ix progId hCpi) hPol hSwCpi hSwSp hWfW hAllLoW hReachNeW hPidEqOfW hCall
  have h0 := hParseSwap _ h0W
  have hCR0 := hReachSwap _ _ _ hCR0W; have hCR1 := hReachSwap _ _ _ hCR1W
  have hCR3 := hReachSwap _ _ _ hCR3W; have hCR5 := hReachSwap _ _ _ hCR5W
  have ndDex : sPre.mem dex = ABI.nonDupMarker := by rw [← hSwMem]; exact ndDexW
  have ndTp : sPre.mem takerPfl = ABI.nonDupMarker := by rw [← hSwMem]; exact ndTpW
  have ndLp : sPre.mem lpPfl = ABI.nonDupMarker := by rw [← hSwMem]; exact ndLpW
  have ndMc : sPre.mem matcherCtx = ABI.nonDupMarker := by rw [← hSwMem]; exact ndMcW
  have hDexLen : sPre.readU64 (dex + ABI.accDataLenOffset) = DexOff.size := by rw [← hSw64]; exact hDexLenW
  have hTpLen : sPre.readU64 (takerPfl + ABI.accDataLenOffset) = PflOff.size := by rw [← hSw64]; exact hTpLenW
  have hLpLen : sPre.readU64 (lpPfl + ABI.accDataLenOffset) = PflOff.size := by rw [← hSw64]; exact hLpLenW
  have hTpMag : sPre.readU32 (AccountView.dataPtr takerPfl) = MAGIC_PORTFOLIO := by rw [← hSw32]; exact hTpMagW
  have hLpMag : sPre.readU32 (AccountView.dataPtr lpPfl) = MAGIC_PORTFOLIO := by rw [← hSw32]; exact hLpMagW
  have hTpNeLpK : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr takerPfl) ≠ LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr lpPfl) := by
    rw [← hSwPk, ← hSwPk]; exact hTpNeLpKW
  have hMpNePid : LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr matcherProg) ≠ LeanSVM.Verify.readPubkey sPre pid := by
    rw [← hSwPk, ← hSwPk]; exact hMpNePidW
  have hMcOwnMp : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr matcherCtx) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr matcherProg) := by
    rw [← hSwPk, ← hSwPk]; exact hMcOwnMpW
  have hmcLen : mcLen = sPre.readU64 (matcherCtx + ABI.accDataLenOffset) := by rw [← hSw64]; exact hmcLenW
  have hW5Pre : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) →
      w5.mem x = sPre.mem x := fun x hx hnm => by rw [← hSwMem]; exact hW5PreW x hx hnm
  have hMktsValid : ∀ m ∈ mkts, (∃ st, 6 ≤ st ∧ st < n.toNat ∧ UserSecurity.CursorReachableN dex sPre st m) ∧
      sPre.mem m = ABI.nonDupMarker ∧ sPre.readU64 (m + ABI.accDataLenOffset) = MktOff.size ∧
      sPre.readU32 (AccountView.dataPtr m) = MAGIC_MARKET := fun m hm =>
    let ⟨⟨st, h1, h2, h3⟩, h4, h5, h6⟩ := hMktsValidW m hm
    ⟨⟨st, h1, h2, hReachSwap _ _ _ h3⟩, by rw [← hSwMem]; exact h4, by rw [← hSw64]; exact h5, by rw [← hSw32]; exact h6⟩
  obtain ⟨jd, hjd, hDEq, hPidEq, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨0, by omega, hCR0⟩
  obtain ⟨jtp, hjtp, hTpEq, _, hndTpFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨1, by omega, hCR1⟩
  obtain ⟨jlp, hjlp, hLpEq, _, hndLpFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨3, by omega, hCR3⟩
  obtain ⟨jmc, hjmc, hMcEq, _, hndMcFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨5, by omega, hCR5⟩
  have hndD := hndDFn ndDex; have hndTp := hndTpFn ndTp; have hndLp := hndLpFn ndLp; have hndMc := hndMcFn ndMc
  have hDSz := slot_size_of_readU64 hB hjd hndD (hDEq ▸ hDexLen)
  have hTpSz := slot_size_of_readU64 hB hjtp hndTp (hTpEq ▸ hTpLen)
  have hLpSz := slot_size_of_readU64 hB hjlp hndLp (hLpEq ▸ hLpLen)
  -- Collect market slot indices & `ValidLayout2` + key disjointness
  have hMktIdx : ∀ m ∈ mkts, ∃ (jm : Nat) (hjm : jm < metas.length)
      (_hndM : ((txAccSpecs c metas signers)[jm]'(by rw [txAccSpecs_length]; exact hjm)).isDup = false),
      m = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm ∧ (c.acctOrEmpty (metas[jm]'hjm).key).data.size = MktOff.size.toNat := fun m hm => by
    have ⟨⟨st, _, hStLt, hStR⟩, hNdM, hLenM, _⟩ := hMktsValid m hm
    obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB h0 ⟨st, hStLt, hStR⟩
    exact ⟨jm, hjm, hndMFn hNdM, hMEq, slot_size_of_readU64 hB hjm (hndMFn hNdM) (hMEq ▸ hLenM)⟩
  have hTpNeLp : jtp ≠ jlp := fun h => by subst h; exact hTpNeLpK (by rw [hTpEq, hLpEq])
  have hMktsOk := op23_matcher_p1_mktsOk (progId := progId) hB hjd hjtp hjlp hndD hndTp hndLp hDEq hTpEq hLpEq hDSz hTpSz hLpSz hTpNeLp hMktIdx
  have ⟨hLoopOut, hLoopLeg⟩ := op23_settle_loop_p1 hDLoD hTpLoD hLpLoD
    hDNW hTpNW hLpNW hMktsOk hk8 hMktsLenK hArgsCtx hCtxMkt hMktHi 8 0 (by decide) w5 sPost
    hW5SpLo hW5SpHi hW5Rd8 hW5Rd24 hW5Rd32 (fun l hl => hW5Arr l (by rw [hMktsLenK]; exact hl)) kw5
  -- Relate matcherCtx exclusion for ANY `progId`-owned account (since `matcherCtx.owner = matcherProg ≠ progId`!)
  have hMcInfo := serializeTx_slot_info c metas signers ix progId hB hjmc hndMc
  have hMcOwnNe : (c.acctOrEmpty (metas[jmc]'hjmc).key).owner ≠ progId := fun hEq =>
    hMpNePid (hMcOwnMp.symm.trans ((hMcEq ▸ hMcInfo.2.2.2.2.1).trans (hEq.trans hPidEq.symm)))
  have hMcLenEq : mcLen.toNat = (c.acctOrEmpty (metas[jmc]'hjmc).key).data.size := by
    rw [hmcLen, hMcEq, hMcInfo.2.2.2.2.2.2.1, UInt64.toNat_ofNat']
    have hSm := hB.2.1 (metas[jmc]'hjmc) (List.getElem_mem hjmc)
    exact Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)
  have hPreW5 : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) x →
      w5.mem x = sPre.mem x := fun j hj hnd hOwn x hx => by
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hxLo : ACC_MEM_LO.toNat ≤ x.toNat := by unfold inSpanNat at hx; omega
    have hNeMc : j ≠ jmc := fun h => by subst h; exact hMcOwnNe hOwn
    have hNMc : ¬ (matcherCtx.toNat + 72 ≤ x.toNat ∧ x.toNat < matcherCtx.toNat + 88 + mcLen.toNat + 10240) := fun h => by
      have hD := slot_disj_span_of_ne (progId := progId) hB hj hjmc hNeMc hnd hndMc
      rw [hMcEq, hMcLenEq] at h; unfold inSpanNat at hx; rcases hD with d | d <;> omega
    exact hW5Pre x hxLo hNMc
  exact ⟨jtp, jlp, hjtp, hjlp, hndTp, hndLp, mkts, hMktIdx, hTpSz, hLpSz, hTpEq ▸ hTpMag, hLpEq ▸ hLpMag,
    fun j hj hnd hOwn hSz =>
      op23_matcher_p1_slot_branch hB hjd hjtp hjlp hjmc hj hndD hndTp hndLp hndMc hnd h0 hCR5 (by omega)
        hDEq hTpEq hLpEq hMcEq hDSz hTpSz hLpSz hMcLenEq hMktsValid hMktIdx hW5Pre (hPreW5 j hj hnd hOwn)
        hLoopOut hLoopLeg hSz⟩

/-- **Op 23 (`handleTradeWithMatcher`) P1 slot preservation** under ANY external matcher `hCpi` satisfying `CpiPolicy`. -/
private theorem op23_matcher_pfl_leg_pres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicy progId hCpi)
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB)
    (hCall : Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    PflLegOrClosePres c metas signers ix progId pKey slotB sPost := by
  obtain ⟨_, _, _, _, _, _, mkts, hMktIdx, _, _, _, _, hPres⟩ := op23_matcher_p1_frame hB hPol hCall
  intro j hj hnd hkj
  have hOwnJ : (c.acctOrEmpty (metas[j]'hj).key).owner = progId := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.1
  have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.2.1
  have ⟨hO, hL, _, hSlot⟩ := hPres j hj hnd hOwnJ hSzJ
  have ⟨hActS, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
  have hMkNe : ∀ m ∈ mkts, LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId)
      (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (UInt64.ofNat slotB) + LegOff.market) ≠
      LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr m) := fun m hm => by
    obtain ⟨jm, hjm, hndM, hMEq, _⟩ := hMktIdx m hm
    rw [hMktS, hMEq, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1]
    exact Ne.symm (hNoMktB _ (List.getElem_mem hjm))
  have ⟨hMg, hLg⟩ := hSlot slotB hSlotB hActS hMkNe
  exact ⟨hO, hL, Or.inl fun x hx => hx.elim (hMg x) (hLg x)⟩

/-! ### Op 5 (`handleInitPortfolio`) Frame + Complete 24-Opcode P1 Dispatch & Closed-Portfolio Absorbing -/

theorem op5_pfl_frame {input : Ptr} {s s' : SvmState}
    (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWf : TxSlotsWellFormed s input) (hCall : Program.handleInitPortfolio input s = .ok () s') :
    ∃ (n : UInt64) (dex pfl : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      UserSecurity.AccInTx n dex s dex ∧ UserSecurity.AccInTx n dex s pfl ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size ∧
      s.readU32 (AccountView.dataPtr pfl) = 0 ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat →
        ¬ inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x →
        ¬ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x → s'.mem x = s.mem x) := by
  unfold Program.handleInitPortfolio at hCall
  obtain ⟨⟨dex, pfl, owner, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseStrict3_ok_pure h0; subst s0
  obtain ⟨n, hP0, _, _, hRD, hRP, _⟩ := UserSecurity.parseStrict3_reach h0
  have ⟨ndD, ndP, _⟩ := ChainLift.parseStrict3_nonDup h0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure h1).1] at k
  obtain ⟨_, s2, h2, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure h2] at k
  obtain ⟨_, s3, h3, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h3; subst s3
  obtain ⟨_, s4, h4, k⟩ := bind_ok_elim k; have ⟨_, _, hPLen, hPMag0⟩ := UserSecurity.checkFreshAccount_ok_pure h4; subst s4
  obtain ⟨pid, s5, h5, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure h5).2] at k
  obtain ⟨pid1, s6, h6, k⟩ := bind_ok_elim k; rw [(UserSecurity.checkedAdd64_ok_pure h6).2.2.2] at k
  have ⟨hDLo, hDHi⟩ := (hWf n dex ix progId hP0).1 dex hRD ndD
  have ⟨hPLo, hPHi⟩ := (hWf n dex ix progId hP0).1 pfl hRP ndP
  have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
  have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
  let R5 : UInt64 → Prop := fun x => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat x ∨ inSpanNat (AccountView.dataPtr pfl) PflOff.size.toNat x
  have hTail : CpiFreeSpec R5 0 (do
      storeU64 (AccountView.dataPtr dex) DexOff.nextPortfolioId pid1
      let fData := AccountView.dataPtr pfl
      Program.zeroWordsLoop fData 0 (PflOff.size >>> 3)
      storeU32 fData PflOff.magic MAGIC_PORTFOLIO
      storeU8 fData PflOff.legCount 0
      storeU64 fData PflOff.portfolioId pid
      pubkeyCopy (fData + PflOff.dex) (AccountView.keyPtr dex)
      pubkeyCopy (fData + PflOff.owner) (AccountView.keyPtr owner)) :=
    cfs_bind0 (cfs_storeU64_in (sz := DexOff.size.toNat) hDNW (by decide) fun _ => Or.inl) fun _ =>
    cfs_have <|
    cfs_bind0 (ChainOpSwap.cfs_zeroWordsLoop_in (sz := PflOff.size.toNat) hPNW (fun _ => Or.inr) (PflOff.size >>> 3).toNat 0 (PflOff.size >>> 3) rfl (by decide)) fun _ =>
    cfs_bind0 (cfs_storeU32_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr) fun _ =>
    cfs_bind0 (cfs_storeU8_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr) fun _ =>
    cfs_bind0 (cfs_storeU64_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr) fun _ =>
    cfs_bind0 (cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr) fun _ =>
    cfs_pubkeyCopy_in (sz := PflOff.size.toNat) (Nat.le_of_lt hPNW) (by decide) fun _ => Or.inr
  have ⟨_, _, _, _, hM⟩ := hTail.2 s () s' (Nat.zero_le _) hSpHi k
  exact ⟨n, dex, pfl, ix, progId, hP0, hRD, hRP, ndD, ndP, hDLen, hPLen, hPMag0, fun x hx hND hNP => hM x hx (fun h => h.elim hND hNP)⟩

/-- Helper: `InPflProt` is disjoint from any account's 8-byte lamports field (`acc + 72..79`). -/
private theorem pfl_prot_not_lamports
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    (hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat)
    {slotB : Nat} (hSlotB : slotB < MAX_LEGS.toNat) {x : UInt64}
    (hx : InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB x) :
    ¬ inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k + ABI.accLamportsOffset) 8 x := fun hLam => by
  have hIj := serializeTx_slot_info c metas signers ix progId hB hj hndJ
  have hIk := serializeTx_slot_info c metas signers ix progId hB hk hndK
  have h72 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (b := ABI.accLamportsOffset) (by have := hIk.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
  unfold inSpan at hLam; rw [h72] at hLam; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
  by_cases heq : j = k
  · subst heq
    have h40 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by have := hIj.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
    have h80 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by have := hIj.2.1; have : (80 : UInt64).toNat = 80 := rfl; omega)
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [hDN, ← hSzJ]; have := hIj.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hSlU : (UInt64.ofNat slotB).toNat < MAX_LEGS.toNat := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)]; exact hSlotB
    rcases hx with h1 | h2 | h3 | h4
    · unfold inSpanNat at h1; rw [h40] at h1; have : (40 : UInt64).toNat = 40 := rfl; omega
    · unfold inSpanNat at h2; rw [h80] at h2; have : (80 : UInt64).toNat = 80 := rfl; omega
    · unfold inSpanNat at h3; rw [hDN] at h3; omega
    · have hLpN := legPtrAt_toNat hPNW hSlU; unfold inSpanNat at h4; rw [hLpN, hDN] at h4; unfold legByteOff at h4; omega
  · have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hndJ hSzJ hSlotB hx
    exact not_in_other_slot_full (progId := progId) (szJ := 88) hB hj hk heq hndJ hndK hxIn (by omega) ⟨by omega, by omega⟩

/-- **UNIFIED 24-OPCODE `Program.dispatch` P1 OTHER-LEG PRESERVATION (`defaultCpiHandler`)**:
    Covers ALL 24 opcodes (`0..23`) of compiled `Percolator.Program.dispatch`! Whenever `mktB ∉ metas`,
    `pKey`'s `leg[slotB]` on `mktB` is 100% bit-identical (or `pKey` was closed to `MAGIC_CLOSED` by Op 19). -/
private theorem p1_dispatch_other_leg
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    PflLegOrClosePres c metas signers ix progId pKey slotB sPost := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  have hSzP : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.2.1
  have hOwnP : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).owner = progId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hAct.1
  have hMagP : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey → sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_PORTFOLIO := fun j hj hnd hkj => by
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hD0 : ∀ t, t < 4 → sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t) = byteArrayRead pA.data t := fun t ht => by
      have h := hI.2.2.2.2.2.2.2.2.2 t (by unfold Chain.acctOrEmpty; rw [hkj, hOld, hAct.2.1]; have : PflOff.size.toNat = 976 := rfl; omega)
      unfold Chain.acctOrEmpty at h; rw [hkj, hOld] at h; exact h
    unfold SvmState.readU32; have hM := hAct.2.2; unfold byteArrayReadU32 at hM
    have h0' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayRead pA.data 0 := by simpa [u64_add_0] using hD0 0 (by decide)
    have h1' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 1) = byteArrayRead pA.data 1 := hD0 1 (by decide)
    have h2' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 2) = byteArrayRead pA.data 2 := hD0 2 (by decide)
    have h3' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 3) = byteArrayRead pA.data 3 := hD0 3 (by decide)
    rw [h0', h1', h2', h3']; exact hM
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = pKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnP j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨op, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h2).2] at k
  by_cases h00 : (op == IxOp.initDex) = true
  · simp only [h00, ↓reduceIte] at k
    obtain ⟨_, dex, adm, vp, _, _, hP0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen, _, hFr⟩ :=
      ChainOpFrames.op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRA
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hVSz := slot_size_of_readU64 hB hjv hndV hVLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (pfl_prot_not_lamports (progId := progId) hB hj hja hnd hndA (hSzP j hj hkj) hSlotB hx)
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hVSz; exact absurd hVSz (by decide)) hnd hndV hxIn (by omega))
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h01 : (op == IxOp.updateCreateFee) = true
  · simp only [h01, ↓reduceIte] at k; unfold Program.handleUpdateCreateFee at k; cases k
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h02 : (op == IxOp.createMarket) = true
  · simp only [h02, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, _, cTok, fvTok, _, _, cf, hP0, hRD, hRM, _, hRC, hRF, ndD, ndM, _, ndC, ndF, _, hDLen, hMLen, _, _, _, _, hZ, hNZ⟩ :=
      ChainOpFrames.op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jc, hjc, rfl, _, hndCFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRC
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRF
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC; have hndF := hndFFn ndF
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hId := serializeTx_slot_info c metas signers ix progId hB hjd hndD
    have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hId.2.1; omega), ← hDSz]; have := hId.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hND : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := fun h =>
        not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
          (by have hOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextMarketId) (by have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
              unfold inSpanNat at h ⊢; rw [hOff] at h; have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
      have hNM : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x :=
        not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
      by_cases hcf : cf = 0
      · exact hZ hcf x hxLo hND hNM
      · have ⟨hCO, hFO, _, _, _, _, hFr, _⟩ := hNZ hcf
        exact hFr x hxLo hND hNM
          (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjc (hNeSplSlot j jc hj hjc hndC hkj hCO) hnd hndC hxIn (by omega))
          (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFO) hnd hndF hxIn (by omega))
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h03 : (op == IxOp.updateMarketAuth) = true
  · simp only [h03, ↓reduceIte] at k; unfold Program.handleUpdateMarketAuth at k; cases k
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h04 : (op == IxOp.updateOracle) = true
  · simp only [h04, ↓reduceIte] at k
    obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
    obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1
    have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have ⟨_, _, _, _, _, _, hFr, _⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h05 : (op == IxOp.initPortfolio) = true
  · simp only [h05, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, _, _, hP0, hRD, hRP, ndD, ndP, hDLen, hPLen, hPMag0, hFr⟩ := op5_pfl_frame (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; exact absurd ((hMagP j hj hnd hkj).symm.trans hPMag0) (by decide)) hnd hndP hxIn (by rw [hPSz]; omega))
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h06 : (op == IxOp.depositCollateral) = true
  · simp only [h06, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, oTok, vp, _, _, hP0, hRD, hRP, hRO, hRV, ndD, ndP, ndO, ndV, hDLen, hPLen, hOO, hVO, hFr⟩ :=
      op6_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRO
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        ?_
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjo (hNeSplSlot j jo hj hjo hndO hkj hOO) hnd hndO hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      by_cases heq : j = jp
      · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      · exact fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
          (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h07 : (op == IxOp.withdrawCollateral) = true
  · simp only [h07, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, dTok, vp, _, _, hP0, hRD, hRP, hRDT, hRV, ndD, ndP, ndDT, ndV, hDLen, hPLen, hVO, hDTO, hFr⟩ :=
      op7_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        ?_
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
      by_cases heq : j = jp
      · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      · exact fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
          (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h08 : (op == IxOp.depositInsurance) = true
  · simp only [h08, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, rec, _, lpTok, vp, _, _, hP0, hRD, hRM, hRR, _, hRLT, hRV, ndD, ndM, _, ndLT, ndV, _, hDLen, hMLen, _, _, _, _, hLTO, hVO, _, _, _, _, hCase, _⟩ :=
      ChainOpInsSwaps.op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
    obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hND := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
      have hNM := not_in_other_slot_data (progId := progId) (szJ := 352) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
      have hNLT := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplSlot j jlt hj hjlt hndLT hkj hLTO) hnd hndLT hxIn (by omega)
      have hNV := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega)
      rcases hCase with hFr | ⟨ndR, hRLen, _, hFr⟩
      · exact hFr x hxLo hND hNM hNLT hNV
      · have hndR := hndRFn ndR; have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
        exact hFr x hxLo hND hNM (not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega)) hNLT hNV
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h09 : (op == IxOp.withdrawInsurance) = true
  · simp only [h09, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, rec, dTok, vp, _, _, hP0, hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV, hDLen, hMLen, _, hRLen, _, _, _, _, hCase⟩ :=
      ChainOpInsSwaps.op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hND := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
      have hNM := not_in_other_slot_data (progId := progId) (szJ := 352) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
      have hNR := not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega)
      rcases hCase with hFr | ⟨hVO, hDTO, _, _, _, hFr, _⟩
      · exact hFr x hxLo hND hNM hNR
      · exact hFr x hxLo hND hNM hNR
          (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
          (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h10 : (op == IxOp.refreshLeg) = true
  · simp only [h10, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, hMkEq, hFr⟩ :=
      op10_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)) ?_ ?_
      · by_cases heq : j = jp
        · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
        · exact fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      · by_cases heq : j = jp
        · subst heq
          have ⟨_, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
          have hSlNe : sl.toNat ≠ slotB := fun h => by
            have hEqU : sl = UInt64.ofNat slotB := UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)])
            rw [hEqU, hMktS, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1] at hMkEq
            exact hNoMktB _ (List.getElem_mem hjm) hMkEq.symm
          exact pfl_prot_not_in_other_leg (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hSlLt hSlNe hx
        · have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
          have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
            rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          have hLN := legPtrAt_toNat hPNW hSlLt
          exact fun hl => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h11 : (op == IxOp.trade) = true
  · simp only [h11, ↓reduceIte] at k; exact op11_pfl_leg_pres hB hOld hAct hSlotB hLegAct hLegMkt hNoMktB k
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h12 : (op == IxOp.liquidate) = true
  · simp only [h12, ↓reduceIte] at k; exact op12_pfl_leg_pres hB hNeSpl hOld hAct hSlotB hLegAct hLegMkt hNoMktB k
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h13 : (op == IxOp.clearDeadLeg) = true
  · simp only [h13, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, hMkEq, hFr⟩ :=
      op13_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)) ?_ ?_
      · by_cases heq : j = jp
        · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
        · exact fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      · by_cases heq : j = jp
        · subst heq
          have ⟨_, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
          have hSlNe : sl.toNat ≠ slotB := fun h => by
            have hEqU : sl = UInt64.ofNat slotB := UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)])
            rw [hEqU, hMktS, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1] at hMkEq
            exact hNoMktB _ (List.getElem_mem hjm) hMkEq.symm
          exact pfl_prot_not_in_other_leg (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hSlLt hSlNe hx
        · have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
          have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
            rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          have hLN := legPtrAt_toNat hPNW hSlLt
          exact fun hl => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h14 : (op == IxOp.startWindDown) = true
  · simp only [h14, ↓reduceIte] at k
    obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
    obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1
    have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hNM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
      exact hFr x hxLo
        (fun hEq => hNM (by have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
        (fun hIn => hNM (by have h128 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.windDownSlot) (by have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold UserSecurity.inSpan at hIn; rw [h128] at hIn; unfold inSpanNat; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h15 : (op == IxOp.forceClosePair) = true
  · simp only [h15, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pflL, pflS, _, _, slL, slS, hP0, hRD, hRM, hRL, hRS, ndD, ndM, ndL, ndS, hDLen, hMLen, hLLen, hSLen, hLLt, hSLt, hMkL, hMkS, hFr⟩ :=
      op15_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRL
    obtain ⟨js, hjs, rfl, _, hndSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRS
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndS := hndSFn ndS
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hLSz := slot_size_of_readU64 hB hjl hndL hLLen; have hSSz := slot_size_of_readU64 hB hjs hndS hSLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hNotP : ∀ (jp : Nat) (hjp : jp < metas.length) (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
          (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat) (sl : UInt64) (hSl : sl.toNat < MAX_LEGS.toNat),
          LeanSVM.Verify.readPubkey sPre (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl + LegOff.market) =
            LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) →
          ¬ inPflHdr4 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) x ∧
          ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl) PflOff.legStride.toNat x := fun jp hjp hndP hPSz sl hSl hMk => by
        by_cases heq : j = jp
        · subst heq
          have ⟨_, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
          have hSlNe : sl.toNat ≠ slotB := fun h => by
            have hEqU : sl = UInt64.ofNat slotB := UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)])
            rw [hEqU, hMktS, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1] at hMk
            exact hNoMktB _ (List.getElem_mem hjm) hMk.symm
          exact ⟨pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx,
                 pfl_prot_not_in_other_leg (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hSl hSlNe hx⟩
        · have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
          have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
            rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          have hLN := legPtrAt_toNat hPNW hSl
          exact ⟨fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
                  (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega),
                 fun hl => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
                  (by unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)⟩
      have hNL := hNotP jl hjl hndL hLSz slL hLLt hMkL
      have hNS := hNotP js hjs hndS hSSz slS hSLt hMkS
      exact hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
        hNL.1 hNS.1 hNL.2 hNS.2
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h16 : (op == IxOp.resolveMarket) = true
  · simp only [h16, ↓reduceIte] at k
    obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext k
    obtain ⟨_, hP0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndD := hndDFn (ChainLift.parseStrict2_nonDup hP2).1; have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).2
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hNeDM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
    have hId := serializeTx_slot_info c metas signers ix progId hB hjd hndD; have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hDisjDM : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size := by
      have hD := slot_disj_span_of_ne (progId := progId) hB hjd hjm hNeDM hndD hndM
      rw [UserSecurity.spansDisjoint, dataPtr_toNat_of_lt (by have := hId.2.1; omega), dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hDSz, ← hMSz]; rcases hD with d | d; left; omega; right; omega
    have hFr := (hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)) hDisjDM).2.2.2.2.2.2.2.2.2.2.2.1
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h17 : (op == IxOp.claimResolved) = true
  · simp only [h17, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, hMkEq, hFr⟩ :=
      op17_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)) ?_ ?_
      · by_cases heq : j = jp
        · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
        · exact fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
      · by_cases heq : j = jp
        · subst heq
          have ⟨_, hMktS⟩ := serializeTx_pfl_leg_active_mkt hB hOld hAct hSlotB hLegAct hLegMkt hj hnd hkj
          have hSlNe : sl.toNat ≠ slotB := fun h => by
            have hEqU : sl = UInt64.ofNat slotB := UInt64.toNat_inj.mp (by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)])
            rw [hEqU, hMktS, (serializeTx_slot_info c metas signers ix progId hB hjm hndM).2.2.2.1] at hMkEq
            exact hNoMktB _ (List.getElem_mem hjm) hMkEq.symm
          exact pfl_prot_not_in_other_leg (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hSlLt hSlNe hx
        · have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
          have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
            rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
          have hLN := legPtrAt_toNat hPNW hSlLt
          exact fun hl => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
            (by unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h18 : (op == IxOp.tombstoneMarket) = true
  · simp only [h18, ↓reduceIte] at k
    obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec k
    obtain ⟨_, hP0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict1_nonDup hP1)
    have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      have hNM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
      exact hFr x fun hEq => hNM (by have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h19 : (op == IxOp.closeAccount) = true
  · simp only [h19, ↓reduceIte] at k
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
      subst s'
      by_cases hnd : (b == ABI.nonDupMarker) = true
      · simp only [hnd, ↓reduceIte] at hResDup; cases hResDup; exact ⟨hRDestRaw, by rw [← hbe]; exact beq_iff_eq.mp hnd⟩
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hResDup; obtain ⟨_, s'', hReq, hResDup⟩ := bind_ok_elim hResDup
        rw [(UserSecurity.require_ok_elim hReq).2] at hResDup; cases hResDup; exact ⟨hRAuth, ndAuth⟩
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRAcc
    obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDest
    have hndA := hndAFn ndAcc; have hndDst := hndDstFn ndDest
    have hIa := serializeTx_slot_info c metas signers ix progId hB hja hndA
    have hIdst := serializeTx_slot_info c metas signers ix progId hB hjdst hndDst
    have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
      have hSm := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
      rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
    have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz
        (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
      have hD := slot_disj_span_of_ne (progId := progId) hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
      have hPDa := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by have := hIa.2.1; omega)
      have hL72 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst) (b := ABI.accLamportsOffset) (by have := hIdst.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
      unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl
      rcases hD with d | d; left; omega; right; omega
    obtain ⟨hClosed, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hja hndA (sz := sz) hSzLeC)
      (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjdst hndDst (sz := 0) (Nat.zero_le _)) hDisjADst
    intro j hj hnd hkj
    have hHdrEq : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
      have hxP : InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB x := hx.elim Or.inl (fun h => Or.inr (Or.inl h))
      have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hxP
      refine hFr x ?_ (pfl_prot_not_lamports (progId := progId) hB hj hja hnd hndA (hSzP j hj hkj) hSlotB hxP)
        (pfl_prot_not_lamports (progId := progId) hB hj hjdst hnd hndDst (hSzP j hj hkj) hSlotB hxP)
      by_cases heq : j = ja
      · subst heq; exact not_in_own_data_of_hdr (progId := progId) hB hj hnd hx
      · exact not_in_other_slot_data (progId := progId) (szJ := sz.toNat) hB hj hja heq hnd hndA hxIn (by omega)
    refine ⟨fun x hx => hHdrEq x (Or.inl hx), fun x hx => hHdrEq x (Or.inr hx), ?_⟩
    by_cases heq : j = ja
    · subst heq; exact Or.inr hClosed
    · exact Or.inl fun x hx => by
        have hxP : InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) slotB x := hx.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
        have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hxP
        exact hFr x (not_in_other_slot_data (progId := progId) (szJ := sz.toNat) hB hj hja heq hnd hndA hxIn (by omega))
          (pfl_prot_not_lamports (progId := progId) hB hj hja hnd hndA (hSzP j hj hkj) hSlotB hxP)
          (pfl_prot_not_lamports (progId := progId) hB hj hjdst hnd hndDst (hSzP j hj hkj) hSlotB hxP)
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h20 : (op == IxOp.sweepSurplus) = true
  · simp only [h20, ↓reduceIte] at k
    obtain ⟨_, dex, fvTok, vp, _, _, hP0, hRD, hRFV, hRV, ndD, ndFV, ndV, hDLen, _, hVO, hFVO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRFV
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndF := hndFFn ndFV; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFVO) hnd hndF hxIn (by omega))
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h21 : (op == IxOp.claimReward) = true
  · simp only [h21, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, dTok, vp, _, _, hP0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, _, _, hVO, hDTO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx =>
      have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      hFr x hxLo
        (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
        (fun h => not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
          (by have hOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
              unfold inSpanNat at h ⊢; rw [hOff] at h; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h22 : (op == IxOp.setPortfolioMatcher) = true
  · simp only [h22, ↓reduceIte] at k
    obtain ⟨n, pfl, _, _, _, hP0, hn2, _, _, _, hPLen, _, _, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec k
    have ndP : sPre.mem pfl = ABI.nonDupMarker := by
      unfold Program.handleSetPortfolioMatcher at k
      obtain ⟨⟨_, _, _, _⟩, s0', hp0, k0⟩ := bind_ok_elim k; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0'; rw [hP0] at hp0; cases hp0
      obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim ha1).2] at k0
      obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; rw [UserSecurity.nextCursor_ok_pure ha2] at k0
      obtain ⟨_, _, ha3, _⟩ := bind_ok_elim k0; exact (ChainOpSplSwaps.perc_requireNonDup_ok ha3).1
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨0, by omega, .zero⟩
    have hndP := hndPFn ndP; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    obtain ⟨_, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
    have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hMcOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (b := PflOff.matcherCtx) (by have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    exact pflLegOrClosePres_of_prot fun j hj hnd hkj x hx => by
      have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx
      refine hFr x fun hMc => ?_
      have hInHdr : inPflHdr4 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) x := by
        unfold UserSecurity.inSpan at hMc; rw [hMcOff] at hMc; unfold inPflHdr4
        have : PflOff.matcherCtx.toNat = 112 := rfl; have : (32 : UInt64).toNat = 32 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega
      by_cases heq : j = jp
      · subst heq; exact pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) hSlotB hx hInHdr
      · exact not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
          (by unfold inPflHdr4 at hInHdr; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h23 : (op == IxOp.tradeWithMatcher) = true
  · simp only [h23, ↓reduceIte] at k
    exact absurd k (ChainBridge.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _))
  · simp only [h23, Bool.false_eq_true, ↓reduceIte] at k; cases k

/-- Op 11 (`handleTrade`) closed-portfolio preservation helper. -/
private theorem p1_closedPfl_op11
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey : Pubkey} {pA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hOld : c.accts pKey = some pA) (hClosed : ChainPflClosed progId pA)
    (hCall : Program.handleTrade ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∀ (j : Nat) (hj : j < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey →
      ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
            inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
            inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x) →
      sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hSzP : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hClosed.2.1
  have hMagC : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey → sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_CLOSED := fun j hj hnd hkj => by
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hD0 : ∀ t, t < 4 → sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t) = byteArrayRead pA.data t := fun t ht => by
      have h := hI.2.2.2.2.2.2.2.2.2 t (by unfold Chain.acctOrEmpty; rw [hkj, hOld, hClosed.2.1]; have : PflOff.size.toNat = 976 := rfl; omega)
      unfold Chain.acctOrEmpty at h; rw [hkj, hOld] at h; exact h
    unfold SvmState.readU32; have hM := hClosed.2.2; unfold byteArrayReadU32 at hM
    have h0' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayRead pA.data 0 := by simpa [u64_add_0] using hD0 0 (by decide)
    have h1' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 1) = byteArrayRead pA.data 1 := hD0 1 (by decide)
    have h2' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 2) = byteArrayRead pA.data 2 := hD0 2 (by decide)
    have h3' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 3) = byteArrayRead pA.data 3 := hD0 3 (by decide)
    rw [h0', h1', h2', h3']; exact hM
  unfold Program.handleTrade at hCall
  obtain ⟨⟨dex, mkt, pflL, ownerL, pflS, ownerSRaw, ix0, pid⟩, a0, ha0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parse6_ok_pure ha0; subst a0
  obtain ⟨n, hP0, hRD, hRM, hRL, _, hRS, _⟩ := UserSecurity.parse6_reach ha0
  obtain ⟨_, a1, ha1, k⟩ := bind_ok_elim k; have ⟨ndD, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha1; subst a1
  obtain ⟨_, a2, ha2, k⟩ := bind_ok_elim k; have ⟨ndM, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha2; subst a2
  obtain ⟨_, a3, ha3, k⟩ := bind_ok_elim k; have ⟨ndL, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha3; subst a3
  obtain ⟨_, a4, ha4, k⟩ := bind_ok_elim k; rw [(ChainOpSplSwaps.perc_requireNonDup_ok ha4).2] at k
  obtain ⟨_, a5, ha5, k⟩ := bind_ok_elim k; have ⟨ndS, _⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha5; subst a5
  obtain ⟨_, a6, ha6, k⟩ := bind_ok_elim k; rw [(UserSecurity.resolveDup_ok_pure ha6).1] at k
  obtain ⟨_, a7, ha7, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ha7).2] at k
  obtain ⟨_, a8, ha8, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure ha8).1] at k
  obtain ⟨_, a9, ha9, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireSigner_ok_pure ha9).1] at k
  obtain ⟨_, a10, ha10, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ha10] at k
  obtain ⟨_, a11, ha11, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ha11] at k
  obtain ⟨_, a12, ha12, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ha12] at k
  obtain ⟨_, a13, ha13, k⟩ := bind_ok_elim k; rw [UserSecurity.requireWritable_ok_pure ha13] at k
  obtain ⟨_, a14, ha14, k⟩ := bind_ok_elim k; have ⟨_, hLNeSK⟩ := ChainOpSplSwaps.requireKeyNe_ok ha14; subst a14
  obtain ⟨_, a15, ha15, k⟩ := bind_ok_elim k; have ⟨_, _, hDLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha15; subst a15
  obtain ⟨_, a16, ha16, k⟩ := bind_ok_elim k; have ⟨_, _, hMLen, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha16; subst a16
  obtain ⟨_, a17, ha17, k⟩ := bind_ok_elim k; have ⟨_, _, hLLen, hLMag⟩ := UserSecurity.checkOwnedMagic_ok_pure ha17; subst a17
  obtain ⟨_, a18, ha18, k⟩ := bind_ok_elim k; have ⟨_, _, hSLen, hSMag⟩ := UserSecurity.checkOwnedMagic_ok_pure ha18; subst a18
  obtain ⟨_, a19, ha19, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha19).1] at k
  obtain ⟨_, a20, ha20, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha20).1] at k
  obtain ⟨_, a21, ha21, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha21).1] at k
  obtain ⟨_, a22, ha22, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha22).1] at k
  obtain ⟨_, a23, ha23, k⟩ := bind_ok_elim k; rw [(UserSecurity.requireKeyEq_ok_pure ha23).1] at k
  obtain ⟨mode, a24, ha24, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure ha24).2] at k
  obtain ⟨qty, a25, ha25, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU64_ok_pure ha25).2] at k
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
    · obtain ⟨ep, a26, ha26, k⟩ := bind_ok_elim hBr; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure ha26; subst a26; exact ⟨ep, k⟩
    · obtain ⟨_, a26, ha26, k⟩ := bind_ok_elim hBr; cases ha26; exact ⟨0, k⟩
  obtain ⟨_, a27, ha27, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim ha27).2] at k
  obtain ⟨nAcc, a28, ha28, k⟩ := bind_ok_elim k; unfold numAccounts at ha28; rw [(UserSecurity.rawLoadU64_ok_pure ha28).2] at k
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
    · obtain ⟨ts, a29, ha29, k⟩ := bind_ok_elim hBr; have _ := UserSecurity.nextCursor_ok_pure ha29; subst a29; exact ⟨ts, k⟩
    · obtain ⟨_, a29, ha29, k⟩ := bind_ok_elim hBr; cases ha29; exact ⟨0, k⟩
  have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl; have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hAlign8 : ((8 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 8 := by decide
  have hAlign40 : ((40 + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = 40 := by decide
  have hSA : ∀ (sz : UInt64) (u1 u2 : SvmState) (r : Ptr), stackAlloc sz u1 = .ok r u2 →
      r = u1.stackSp - ((sz + 7) &&& 0xFFFFFFFFFFFFFFF8) ∧ u2.stackSp = r ∧ u2.mem = u1.mem := fun _ _ _ _ h => by
    unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl⟩
  have hSt64 : ∀ (base off v : Ptr) (u1 u2 : SvmState), base.toNat + off.toNat + 8 ≤ STACK_MEM_HI.toNat →
      storeU64 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun base off v u1 u2 hHi hu => by
    unfold storeU64 rawStoreU64 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact ⟨rfl, fun x hx => UserSecurity.mem_writeU64_outside_pure _ _ x v (by omega) fun ⟨_, h2⟩ => by omega⟩
  have hSt8 : ∀ (base off : Ptr) (v : UInt8) (u1 u2 : SvmState), base.toNat + off.toNat < STACK_MEM_HI.toNat →
      storeU8 base off v u1 = .ok () u2 → u2.stackSp = u1.stackSp ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u2.mem x = u1.mem x) := fun base off v u1 u2 hHi hu => by
    unfold storeU8 rawStoreU8 at hu; cases hu; have hbo := u64_add_nw (a := base) (b := off) (by omega)
    exact ⟨rfl, fun x hx => mem_writeU8_outside _ _ x v fun hIn => by unfold inSpan at hIn; rw [hbo] at hIn; have : (1 : UInt64).toNat = 1 := rfl; omega⟩
  obtain ⟨mktArr, b1, hb1, k⟩ := bind_ok_elim k; have ⟨hmA, hb1Sp, hb1M⟩ := hSA 8 _ _ _ hb1; rw [hAlign8] at hmA
  have hMaN : mktArr.toNat = STACK_MEM_HI.toNat - 8 := by rw [hmA, hRes.1, u64_sub_nw (by have : (8 : UInt64).toNat = 8 := rfl; omega)]; rfl
  obtain ⟨_, b2, hb2, k⟩ := bind_ok_elim k; have ⟨spb2, mb2⟩ := hSt64 mktArr 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hb2
  obtain ⟨fc, b3, hb3, k⟩ := bind_ok_elim k; have ⟨hfc, hb3Sp, hb3M⟩ := hSA 40 _ _ _ hb3; rw [hAlign40, spb2, hb1Sp] at hfc
  have hFcN : fc.toNat = STACK_MEM_HI.toNat - 48 := by rw [hfc, u64_sub_nw (a := mktArr) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega), hMaN]; have : (40 : UInt64).toNat = 40 := rfl; omega
  obtain ⟨_, c1, hc1, k⟩ := bind_ok_elim k; have ⟨spc1, mc1⟩ := hSt64 fc 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hc1
  obtain ⟨_, c2, hc2, k⟩ := bind_ok_elim k; have ⟨spc2, mc2⟩ := hSt64 fc 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hc2
  obtain ⟨_, c3, hc3, k⟩ := bind_ok_elim k; have ⟨spc3, mc3⟩ := hSt64 fc 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hc3
  obtain ⟨_, c4, hc4, k⟩ := bind_ok_elim k; have ⟨spc4, mc4⟩ := hSt64 fc 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hc4
  obtain ⟨_, c5, hc5, k⟩ := bind_ok_elim k; have ⟨spc5, mc5⟩ := hSt64 fc 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hc5
  obtain ⟨ab, d0, hd0, k⟩ := bind_ok_elim k; have ⟨hab, hd0Sp, hd0M⟩ := hSA 40 _ _ _ hd0; rw [hAlign40, spc5, spc4, spc3, spc2, spc1, hb3Sp] at hab
  have hAbN : ab.toNat = STACK_MEM_HI.toNat - 88 := by rw [hab, u64_sub_nw (a := fc) (b := 40) (by have : (40 : UInt64).toNat = 40 := rfl; omega), hFcN]; have : (40 : UInt64).toNat = 40 := rfl; omega
  obtain ⟨_, d1, hd1, k⟩ := bind_ok_elim k; have ⟨spd1, md1⟩ := hSt64 ab 0 _ _ _ (by have : (0 : UInt64).toNat = 0 := rfl; omega) hd1
  obtain ⟨_, d2, hd2, k⟩ := bind_ok_elim k; have ⟨spd2, md2⟩ := hSt64 ab 8 _ _ _ (by have : (8 : UInt64).toNat = 8 := rfl; omega) hd2
  obtain ⟨_, d3, hd3, k⟩ := bind_ok_elim k; have ⟨spd3, md3⟩ := hSt8 ab 9 _ _ _ (by have : (9 : UInt64).toNat = 9 := rfl; omega) hd3
  obtain ⟨_, d4, hd4, k⟩ := bind_ok_elim k; have ⟨spd4, md4⟩ := hSt64 ab 16 _ _ _ (by have : (16 : UInt64).toNat = 16 := rfl; omega) hd4
  obtain ⟨_, d5, hd5, k⟩ := bind_ok_elim k; have ⟨spd5, md5⟩ := hSt64 ab 24 _ _ _ (by have : (24 : UInt64).toNat = 24 := rfl; omega) hd5
  obtain ⟨_, d6, hd6, k⟩ := bind_ok_elim k; have ⟨spd6, md6⟩ := hSt64 ab 32 _ _ _ (by have : (32 : UInt64).toNat = 32 := rfl; omega) hd6
  have hD6Sp : d6.stackSp = ab := by rw [spd6, spd5, spd4, spd3, spd2, spd1, hd0Sp]
  have hD6Acc : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → d6.mem x = sPre.mem x := fun x hx =>
    (md6 x hx).trans ((md5 x hx).trans ((md4 x hx).trans ((md3 x hx).trans ((md2 x hx).trans ((md1 x hx).trans
      (by rw [hd0M]; exact (mc5 x hx).trans ((mc4 x hx).trans ((mc3 x hx).trans ((mc2 x hx).trans ((mc1 x hx).trans
        (by rw [hb3M]; exact (mb2 x hx).trans (by rw [hb1M]))))))))))))
  obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
  obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
  obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRL
  obtain ⟨js, hjs, rfl, _, hndSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRS
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndS := hndSFn ndS
  have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
  have hLSz := slot_size_of_readU64 hB hjl hndL hLLen; have hSSz := slot_size_of_readU64 hB hjs hndS hSLen
  have hL2 := slot_to_valid_layout2 (progId := progId) hB hjd hjm hjl hjs
    (fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)) (fun h => by subst h; rw [hDSz] at hLSz; exact absurd hLSz (by decide))
    (fun h => by subst h; rw [hDSz] at hSSz; exact absurd hSSz (by decide)) (fun h => by subst h; rw [hMSz] at hLSz; exact absurd hLSz (by decide))
    (fun h => by subst h; rw [hMSz] at hSSz; exact absurd hSSz (by decide)) (fun h => by subst h; exact hLNeSK rfl)
    hndD hndM hndL hndS hDSz hMSz hLSz hSSz
  have hOut : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl)) PflOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) PflOff.size.toNat x →
      sPost.mem x = d6.mem x := by
    by_cases hM4 : (mode == 4) = true
    · simp only [hM4, ↓reduceIte] at k
      exact (tradeNettedCore_frame_outside hL2 (by rw [hD6Sp]; omega) (by rw [hD6Sp]; omega) k).1
    · simp only [hM4, Bool.false_eq_true, ↓reduceIte] at k
      exact (tradeCore_frame_outside hL2 (by rw [hD6Sp]; omega) (by rw [hD6Sp]; omega) k).1
  intro j hj hnd hkj x hx
  have hxP : InPflProt (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 0 x := by
    rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
  have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) hxP
  exact (hOut x hxLo
    (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
    (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
    (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjl (fun h => by subst h; exact absurd ((hMagC j hj hnd hkj).symm.trans hLMag) (by decide)) hnd hndL hxIn (by rw [hLSz]; omega))
    (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjs (fun h => by subst h; exact absurd ((hMagC j hj hnd hkj).symm.trans hSMag) (by decide)) hnd hndS hxIn (by rw [hSSz]; omega))).trans (hD6Acc x hxLo)

/-- **Closed-Portfolio (`ChainPflClosed`) Permanently Absorbing across ALL 24 Opcodes (`defaultCpiHandler`)**:
    Once a portfolio is closed (`MAGIC_CLOSED`), NO opcode can EVER modify its `owner`, `dataLen`, or `magic`! -/
private theorem p1_closedPfl_absorbing_dispatch
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey : Pubkey} {pA : ChainAcct} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hNeSpl : progId ≠ splTokenProgId)
    (hOld : c.accts pKey = some pA) (hClosed : ChainPflClosed progId pA)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost) :
    ∃ pA', (commitTx c metas signers sPost).accts pKey = some pA' ∧ ChainPflClosed progId pA' := by
  let sPre := serializeTx c metas signers ix progId
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hWf := serializeTx_txSlotsWellFormed c metas signers ix progId hB
  suffices hSlot : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) 4 x → sPost.mem x = sPre.mem x) by
    obtain ⟨a', hA', hOwn', hSz', hBytes⟩ := commitTx_acct_bytes_of_slot_agree c metas signers ix progId sPost pKey pA (fun i => i < 4) hB hOld fun j hj hkj hnd =>
      let ⟨hO, hL, hM⟩ := hSlot j hj hkj hnd
      ⟨hO, hL, fun i _ hi4 => by
        have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
        have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
        have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hDN]; have := hIj.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega)
        exact hM _ ⟨by omega, by omega⟩⟩
    have hMag' : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED := by
      unfold byteArrayReadU32
      rw [hBytes 0 (by rw [hClosed.2.1]; decide) (by decide), hBytes 1 (by rw [hClosed.2.1]; decide) (by decide),
          hBytes 2 (by rw [hClosed.2.1]; decide) (by decide), hBytes 3 (by rw [hClosed.2.1]; decide) (by decide)]
      exact hClosed.2.2
    exact ⟨a', hA', hOwn'.trans hClosed.1, hSz'.trans hClosed.2.1, hMag'⟩
  -- Every opcode preserves `owner` (40..72), `dataLen` (80..88), and `magic` (dataPtr + 0..4) of any `MAGIC_CLOSED` portfolio!
  have hSzP : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hClosed.2.1
  have hOwnP : ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey → (c.acctOrEmpty (metas[j]'hj).key).owner = progId := fun j hj hkj => by
    unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hClosed.1
  have hMagC : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey → sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_CLOSED := fun j hj hnd hkj => by
    have hI := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hD0 : ∀ t, t < 4 → sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t) = byteArrayRead pA.data t := fun t ht => by
      have h := hI.2.2.2.2.2.2.2.2.2 t (by unfold Chain.acctOrEmpty; rw [hkj, hOld, hClosed.2.1]; have : PflOff.size.toNat = 976 := rfl; omega)
      unfold Chain.acctOrEmpty at h; rw [hkj, hOld] at h; exact h
    unfold SvmState.readU32; have hM := hClosed.2.2; unfold byteArrayReadU32 at hM
    have h0' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayRead pA.data 0 := by simpa [u64_add_0] using hD0 0 (by decide)
    have h1' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 1) = byteArrayRead pA.data 1 := hD0 1 (by decide)
    have h2' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 2) = byteArrayRead pA.data 2 := hD0 2 (by decide)
    have h3' : sPre.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 3) = byteArrayRead pA.data 3 := hD0 3 (by decide)
    rw [h0', h1', h2', h3']; exact hM
  have hNeSplSlot : ∀ (j js : Nat) (hj : j < metas.length) (hjs : js < metas.length)
      (hndS : ((txAccSpecs c metas signers)[js]'(by rw [txAccSpecs_length]; exact hjs)).isDup = false),
      (metas[j]'hj).key = pKey → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) js)) = splTokenProgId → j ≠ js := fun j js hj hjs hndS hkj hOwnS h => by
    subst h; exact hNeSpl ((hOwnP j hj hkj).symm.trans ((serializeTx_slot_info c metas signers ix progId hB hj hndS).2.2.2.2.1.symm.trans hOwnS))
  have hGoalOf : (∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      (metas[j]'hj).key = pKey → ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
        inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
        inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x) → sPost.mem x = sPre.mem x) →
      ∀ (j : Nat) (hj : j < metas.length), (metas[j]'hj).key = pKey →
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
      (∀ x, inSpanNat (p + 40) 32 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (p + 80) 8 x → sPost.mem x = sPre.mem x) ∧
      (∀ x, inSpanNat (AccountView.dataPtr p) 4 x → sPost.mem x = sPre.mem x) := fun H j hj hkj hnd =>
    ⟨fun x hx => H j hj hnd hkj x (Or.inl hx), fun x hx => H j hj hnd hkj x (Or.inr (Or.inl hx)), fun x hx => H j hj hnd hkj x (Or.inr (Or.inr hx))⟩
  apply hGoalOf
  have hToProt : ∀ {p : Ptr} {x : UInt64}, (inSpanNat (p + 40) 32 x ∨ inSpanNat (p + 80) 8 x ∨ inSpanNat (AccountView.dataPtr p) 4 x) → InPflProt p 0 x := fun hx => by
    rcases hx with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
  unfold Program.dispatch at hDisp
  obtain ⟨⟨_, _, ixS, _⟩, s0, h0, k⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; rw [(UserSecurity.require_ok_elim h1).2] at k
  obtain ⟨op, s2, h2, k⟩ := bind_ok_elim k; rw [(UserSecurity.loadU8_ok_pure h2).2] at k
  -- Helper: any byte in `owner ∪ dataLen ∪ magic` is outside `inPflHdr4` and outside any leg!
  have hNotHdrLeg : ∀ (j jp : Nat) (hj : j < metas.length) (hjp : jp < metas.length)
      (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
      (hndP : ((txAccSpecs c metas signers)[jp]'(by rw [txAccSpecs_length]; exact hjp)).isDup = false)
      (hkj : (metas[j]'hj).key = pKey) (hPSz : (c.acctOrEmpty (metas[jp]'hjp).key).data.size = PflOff.size.toNat)
      (sl : UInt64) (hSl : sl.toNat < MAX_LEGS.toNat) (x : UInt64)
      (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨
            inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x ∨
            inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) 4 x),
      ¬ inPflHdr4 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) x ∧
      ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) sl) PflOff.legStride.toNat x := fun j jp hj hjp hnd hndP hkj hPSz sl hSl x hx => by
    have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by
      rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hLN := legPtrAt_toNat hPNW hSl
    by_cases heq : j = jp
    · subst heq
      have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
      have h40 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 40) (by have := hIj.2.1; have : (40 : UInt64).toNat = 40 := rfl; omega)
      have h80 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (b := 80) (by have := hIj.2.1; have : (80 : UInt64).toNat = 80 := rfl; omega)
      have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
      refine ⟨pfl_prot_not_in_hdr4 (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx), fun hl => ?_⟩
      unfold inSpanNat at hl; rw [hLN, hDN] at hl; unfold legByteOff at hl; have : PflOff.headerSize.toNat = 144 := rfl
      rcases hx with h1 | h2 | h3
      · unfold inSpanNat at h1; rw [h40] at h1; have : (40 : UInt64).toNat = 40 := rfl; omega
      · unfold inSpanNat at h2; rw [h80] at h2; have : (80 : UInt64).toNat = 80 := rfl; omega
      · unfold inSpanNat at h3; rw [hDN] at h3; omega
    · exact ⟨fun hh => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
              (by unfold inPflHdr4 at hh; unfold inSpanNat; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega),
             fun hl => not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp heq hnd hndP hxIn (by rw [hPSz]; omega)
              (by unfold inSpanNat at hl ⊢; rw [hLN] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)⟩
  by_cases h00 : (op == IxOp.initDex) = true
  · simp only [h00, ↓reduceIte] at k
    obtain ⟨_, dex, adm, vp, _, _, hP0, hRD, hRA, hRV, ndD, ndA, ndV, _, hDLen, hVLen, _, hFr⟩ :=
      ChainOpFrames.op0_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRA
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndA := hndAFn ndA; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hVSz := slot_size_of_readU64 hB hjv hndV hVLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (pfl_prot_not_lamports (progId := progId) hB hj hja hnd hndA (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hVSz; exact absurd hVSz (by decide)) hnd hndV hxIn (by omega))
  simp only [h00, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h01 : (op == IxOp.updateCreateFee) = true
  · simp only [h01, ↓reduceIte] at k; unfold Program.handleUpdateCreateFee at k; cases k
  simp only [h01, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h02 : (op == IxOp.createMarket) = true
  · simp only [h02, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, _, cTok, fvTok, _, _, cf, hP0, hRD, hRM, _, hRC, hRF, ndD, ndM, _, ndC, ndF, _, hDLen, hMLen, _, _, _, _, hZ, hNZ⟩ :=
      ChainOpFrames.op2_defaultCpi_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jc, hjc, rfl, _, hndCFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRC
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRF
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndC := hndCFn ndC; have hndF := hndFFn ndF
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hId := serializeTx_slot_info c metas signers ix progId hB hjd hndD
    have hDNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hId.2.1; omega), ← hDSz]; have := hId.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hND : ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.nextMarketId) 8 x := fun h =>
      not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
        (by have hOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) (b := DexOff.nextMarketId) (by have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
            unfold inSpanNat at h ⊢; rw [hOff] at h; have : DexOff.nextMarketId.toNat = 136 := rfl; have : DexOff.size.toNat = 208 := rfl; omega)
    have hNM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
    by_cases hcf : cf = 0
    · exact hZ hcf x hxLo hND hNM
    · have ⟨hCO, hFO, _, _, _, _, hFr, _⟩ := hNZ hcf
      exact hFr x hxLo hND hNM (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjc (hNeSplSlot j jc hj hjc hndC hkj hCO) hnd hndC hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFO) hnd hndF hxIn (by omega))
  simp only [h02, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h03 : (op == IxOp.updateMarketAuth) = true
  · simp only [h03, ↓reduceIte] at k; unfold Program.handleUpdateMarketAuth at k; cases k
  simp only [h03, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h04 : (op == IxOp.updateOracle) = true
  · simp only [h04, ↓reduceIte] at k
    obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, _, hBody⟩ := UserSecurity.compiled_op4_updateOracle_spec_ext (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
    obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have ⟨_, _, _, _, _, _, hFr, _⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
  simp only [h04, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h05 : (op == IxOp.initPortfolio) = true
  · simp only [h05, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, _, _, hP0, hRD, hRP, ndD, ndP, hDLen, hPLen, hPMag0, hFr⟩ := op5_pfl_frame (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := PflOff.size.toNat) hB hj hjp (fun h => by subst h; exact absurd ((hMagC j hj hnd hkj).symm.trans hPMag0) (by decide)) hnd hndP hxIn (by rw [hPSz]; omega))
  simp only [h05, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h06 : (op == IxOp.depositCollateral) = true
  · simp only [h06, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, oTok, vp, _, _, hP0, hRD, hRP, hRO, hRV, ndD, ndP, ndO, ndV, hDLen, hPLen, hOO, hVO, hFr⟩ :=
      op6_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    obtain ⟨jo, hjo, rfl, _, hndOFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRO
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndO := hndOFn ndO; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz 0 (by decide) x hx).1
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjo (hNeSplSlot j jo hj hjo hndO hkj hOO) hnd hndO hxIn (by omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
  simp only [h06, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h07 : (op == IxOp.withdrawCollateral) = true
  · simp only [h07, ↓reduceIte] at k
    obtain ⟨_, dex, pfl, dTok, vp, _, _, hP0, hRD, hRP, hRDT, hRV, ndD, ndP, ndDT, ndV, hDLen, hPLen, hVO, hDTO, hFr⟩ :=
      op7_pfl_leg_frame hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndP := hndPFn ndP; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz 0 (by decide) x hx).1
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h07, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h08 : (op == IxOp.depositInsurance) = true
  · simp only [h08, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, rec, _, lpTok, vp, _, _, hP0, hRD, hRM, hRR, _, hRLT, hRV, ndD, ndM, _, ndLT, ndV, _, hDLen, hMLen, _, _, _, _, hLTO, hVO, _, _, _, _, hCase, _⟩ :=
      ChainOpInsSwaps.op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
    obtain ⟨jlt, hjlt, rfl, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hND := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
    have hNM := not_in_other_slot_data (progId := progId) (szJ := 352) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
    have hNLT := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplSlot j jlt hj hjlt hndLT hkj hLTO) hnd hndLT hxIn (by omega)
    have hNV := not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega)
    rcases hCase with hFr | ⟨ndR, hRLen, _, hFr⟩
    · exact hFr x hxLo hND hNM hNLT hNV
    · have hndR := hndRFn ndR; have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
      exact hFr x hxLo hND hNM (not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega)) hNLT hNV
  simp only [h08, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h09 : (op == IxOp.withdrawInsurance) = true
  · simp only [h09, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, rec, dTok, vp, _, _, hP0, hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV, hDLen, hMLen, _, hRLen, _, _, _, _, hCase⟩ :=
      ChainOpInsSwaps.op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jr, hjr, rfl, _, hndRFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRR
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hRSz := slot_size_of_readU64 hB hjr hndR hRLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hND := not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega)
    have hNM := not_in_other_slot_data (progId := progId) (szJ := 352) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega)
    have hNR := not_in_other_slot_data (progId := progId) (szJ := InsOff.size.toNat) hB hj hjr (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hRSz; exact absurd hRSz (by decide)) hnd hndR hxIn (by rw [hRSz]; omega)
    rcases hCase with hFr | ⟨hVO, hDTO, _, _, _, hFr, _⟩
    · exact hFr x hxLo hND hNM hNR
    · exact hFr x hxLo hND hNM hNR (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
        (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h09, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h10 : (op == IxOp.refreshLeg) = true
  · simp only [h10, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, _, hFr⟩ :=
      op10_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNL := hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz sl hSlLt x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
      hNL.1 hNL.2
  simp only [h10, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h11 : (op == IxOp.trade) = true
  · simp only [h11, ↓reduceIte] at k; exact p1_closedPfl_op11 hB hOld hClosed k
  simp only [h11, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h12 : (op == IxOp.liquidate) = true
  · simp only [h12, ↓reduceIte] at k
    -- Op 12 NEVER touches `owner`, `dataLen`, or `dataPtr + [0, 4)` of ANY `progId`-owned 976-byte account!
    obtain ⟨n, dex, mkt, pfl, liqTok, mint, vp, tokP, ixS', pid', freshCtx, slotIdx, curSlot, mid, rawClose, remRaw, liqFee, shortfall, mode, side, sMid,
      hP0, hn7, hCR0, hCR1, hCR2, hCR3, hCR5, hCR6, ndD, ndM, ndP, ndLT, ndV, ndT, hDLen, hMLen, hPLen, hLt8, _,
      hSpMLo, hSpMHi, hNotR12Hdr, hMidCase, kPost⟩ := op12_phase12 hB k
    obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨0, by omega, hCR0⟩
    obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨1, by omega, hCR1⟩
    obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨2, by omega, hCR2⟩
    obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨3, by omega, hCR3⟩
    obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨5, by omega, hCR5⟩
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD (hDEq ▸ hDLen); have hMSz := slot_size_of_readU64 hB hjm hndM (hMEq ▸ hMLen); have hPSz := slot_size_of_readU64 hB hjp hndP (hPEq ▸ hPLen)
    have ⟨hDLo, hDHi⟩ := (hWf n dex ixS' pid' hP0).1 dex ⟨0, by omega, hCR0⟩ ndD
    have ⟨hMLo, hMHi⟩ := (hWf n dex ixS' pid' hP0).1 mkt ⟨1, by omega, hCR1⟩ ndM
    have ⟨hPLo, hPHi⟩ := (hWf n dex ixS' pid' hP0).1 pfl ⟨2, by omega, hCR2⟩ ndP
    have ⟨hTLo, hTHi⟩ := (hWf n dex ixS' pid' hP0).1 tokP ⟨6, by omega, hCR6⟩ ndT
    have hDNW : (AccountView.dataPtr dex).toNat + DexOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hDLen] at hDHi; omega
    have hMNW : (AccountView.dataPtr mkt).toNat + MktOff.size.toNat ≤ 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hMLen] at hMHi; omega
    have hPNW : (AccountView.dataPtr pfl).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [ChainOpSplSwaps.dataPtr_toNat (by omega)]; rw [hPLen] at hPHi; omega
    let R12 : UInt64 → Prop := fun y => inSpanNat (AccountView.dataPtr dex) DexOff.size.toNat y ∨ inSpanNat (AccountView.dataPtr mkt) MktOff.size.toNat y ∨
      inPflHdr4 (AccountView.dataPtr pfl) y ∨ inSpanNat (Program.legPtrAt (AccountView.dataPtr pfl) slotIdx) PflOff.legStride.toNat y
    intro j hj hnd hkj x hx
    have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNR12 : ¬ R12 x := by
      have hNL := hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz slotIdx hLt8 x hx
      rintro (hd | hm | hh | hl)
      · exact not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega) (hDEq ▸ hd)
      · exact not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega) (hMEq ▸ hm)
      · exact hNL.1 (hPEq ▸ hh)
      · exact hNL.2 (hPEq ▸ hl)
    have hMidX : sMid.mem x = sPre.mem x := by
      rcases hMidCase with hA | ⟨hVO, hLTO, hB'⟩
      · exact hA x hxLo hNR12
      · exact hB' x hxLo hNR12
          (hVEq ▸ not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj (hVEq ▸ hVO)) hnd hndV hxIn (by omega))
          (hLTEq ▸ not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjlt (hNeSplSlot j jlt hj hjlt hndLT hkj (hLTEq ▸ hLTO)) hnd hndLT hxIn (by omega))
    by_cases hMode1 : (mode == 1) = true
    · simp only [hMode1, ↓reduceIte] at kPost
      obtain ⟨_, a1, ha1, k1⟩ := bind_ok_elim kPost; rw [(UserSecurity.require_ok_elim ha1).2] at k1
      obtain ⟨_, a2, ha2, k1⟩ := bind_ok_elim k1; have ⟨hn9B, ha2e⟩ := UserSecurity.require_ok_elim ha2; rw [ha2e] at k1
      have hn9 : 9 ≤ n.toNat := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hn9B)
      obtain ⟨liqPfl, a3, ha3, k1⟩ := bind_ok_elim k1; have _ := UserSecurity.nextCursor_ok_pure ha3; subst a3
      obtain ⟨liqOwner, a4, ha4, k1⟩ := bind_ok_elim k1; have _ := UserSecurity.nextCursor_ok_pure ha4; subst a4
      obtain ⟨_, a5, ha5, k1⟩ := bind_ok_elim k1; have ⟨ndLPm, ha5e⟩ := ChainOpSplSwaps.perc_requireNonDup_ok ha5; rw [ha5e] at k1
      obtain ⟨_, a6, ha6, k1⟩ := bind_ok_elim k1; rw [(ChainOpSplSwaps.perc_requireNonDup_ok ha6).2] at k1
      obtain ⟨_, a7, ha7, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireSigner_ok_pure ha7).1] at k1
      obtain ⟨_, a8, ha8, k1⟩ := bind_ok_elim k1; rw [UserSecurity.requireWritable_ok_pure ha8] at k1
      obtain ⟨_, a9, ha9, k1⟩ := bind_ok_elim k1; rw [(ChainOpSplSwaps.requireKeyNe_ok ha9).1] at k1
      obtain ⟨_, a10, ha10, k1⟩ := bind_ok_elim k1; have ⟨ha10e, _, hLPLenM, _⟩ := UserSecurity.checkOwnedMagic_ok_pure ha10; rw [ha10e] at k1
      obtain ⟨_, a11, ha11, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure ha11).1] at k1
      obtain ⟨_, a12, ha12, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.requireKeyEq_ok_pure ha12).1] at k1
      obtain ⟨_, a13, ha13, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.loadU64_ok_pure ha13).2] at k1
      obtain ⟨_, a14, ha14, k1⟩ := bind_ok_elim k1; rw [(UserSecurity.require_ok_elim ha14).2] at k1
      -- Since `sMid` agrees with `sPre` on `tokP[0..88)`, `liqPfl` is slot 7 in `sPre`, and `liqPfl` only modifies `inPflHdr4` and `leg[liqSlot]` (NEVER `owner`, `dataLen`, or `magic`!)
      have hRT : UserSecurity.AccInTx n dex sPre tokP := ⟨6, by omega, hCR6⟩
      have hRV : UserSecurity.AccInTx n dex sPre vp := ⟨5, by omega, hCR5⟩
      have hRLT : UserSecurity.AccInTx n dex sPre liqTok := ⟨3, by omega, hCR3⟩
      have hTokHdrEq : ∀ y, inSpanNat tokP 88 y → sMid.mem y = sPre.mem y := fun y hy => by
        have hNRy := hNotR12Hdr tokP hRT ndT y hy
        rcases hMidCase with hA | ⟨_, _, hB'⟩
        · exact hA y (by unfold inSpanNat at hy; omega) hNRy
        · have hDTV := (hWf n dex ixS' pid' hP0).2 tokP vp hRT hRV ndT ndV (cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR6 hCR5)
          have hDTLT := (hWf n dex ixS' pid' hP0).2 tokP liqTok hRT hRLT ndT ndLT (cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR6 hCR3)
          have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          exact hB' y (by unfold inSpanNat at hy; omega) hNRy (fun h => by unfold inSpanNat at hy h; rcases hDTV.2 with d | d <;> omega) (fun h => by unfold inSpanNat at hy h; rcases hDTLT.2 with d | d <;> omega)
      have hNCPre : AccountView.nextCursor tokP sPre = .ok liqPfl sPre := by
        have hDupEq : sMid.mem tokP = sPre.mem tokP := hTokHdrEq tokP ⟨Nat.le_refl _, by omega⟩
        have h80 := u64_add_nw (a := tokP) (b := ABI.accDataLenOffset) (by have : ABI.accDataLenOffset.toNat = 80 := rfl; omega)
        have hLenEq : sMid.readU64 (tokP + ABI.accDataLenOffset) = sPre.readU64 (tokP + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (by rw [h80]; have : ABI.accDataLenOffset.toNat = 80 := rfl; omega) fun y hy =>
            hTokHdrEq y (by unfold inSpan at hy; rw [h80] at hy; unfold inSpanNat; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega)
        have hCondM : (sMid.readU8 tokP == ABI.nonDupMarker) = true := by change (sMid.mem tokP == ABI.nonDupMarker) = true; rw [hDupEq, ndT]; rfl
        have hCondP : (sPre.readU8 tokP == ABI.nonDupMarker) = true := by change (sPre.mem tokP == ABI.nonDupMarker) = true; rw [ndT]; rfl
        unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at ha3 ⊢
        simp only [Bind.bind, SolanaM.bind, Pure.pure, hCondM, hCondP, ↓reduceIte, hLenEq] at ha3 ⊢; cases ha3; rfl
      have hCR7 : UserSecurity.CursorReachableN dex sPre 7 liqPfl := .next hCR6 hNCPre
      have hRLP : UserSecurity.AccInTx n dex sPre liqPfl := ⟨7, by omega, hCR7⟩
      obtain ⟨jlp, hjlp, hLPEq, _, _⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRLP
      -- Note: `liqPfl` has `dataPtr + [0..3]` unchanged by `findOrAllocLegSlot` and `cfs_op12_mode1_after_alloc`, AND `liqPfl.dataPtr + 976 < 2^64` (since `jlp` is non-dup and `len = 976` or we just check `j = jlp` vs `j ≠ jlp`!)
      -- Actually `hLPNW` holds for any non-dup slot 7; let's check `hndLP` using `hLPEq` + `hS7`!
      have hndLP : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false := by
        cases hDupT : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup with
        | false => rfl
        | true =>
          exfalso; have hv := serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2
          have hS7 := hv.slotsValid jlp (by rw [txAccSpecs_length]; exact hjlp); unfold ValidAccSlot at hS7; simp only [hDupT, ↓reduceIte] at hS7
          have hLPLoPre : ACC_MEM_LO.toNat ≤ liqPfl.toNat := by
            have hOffLe : ∀ (specs : List SerializedAccSpec) (l : Nat), l < specs.length → accOffsetNat specs l ≤ totalAccsBytes specs := by
              intro specs; induction specs with | nil => intro _ h; cases h | cons _ rest ih => intro l hl; cases l with | zero => exact Nat.zero_le _ | succ l' => exact Nat.add_le_add_left (ih l' (Nat.lt_of_succ_lt_succ hl)) _
            have hLe := hOffLe (txAccSpecs c metas signers) jlp (by rw [txAccSpecs_length]; exact hjlp)
            have hNoW := hB.2.2; rw [hLPEq]; unfold accPtr
            have h1 := u64_add_nw (a := ACC_MEM_LO) (b := 8) (by have : (8 : UInt64).toNat = 8 := rfl; omega)
            have h2 := u64_add_ofNat_toNat_noWrap (a := ACC_MEM_LO + 8) (k := accOffsetNat (txAccSpecs c metas signers) jlp) (by rw [h1]; have : (8 : UInt64).toNat = 8 := rfl; omega)
            omega
          have hNotInO : ∀ l (hl : l < metas.length), jlp ≠ l → ((txAccSpecs c metas signers)[l]'(by rw [txAccSpecs_length]; exact hl)).isDup = false →
              ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) l) (88 + (c.acctOrEmpty (metas[l]'hl).key).data.size + 10240) liqPfl := fun l hl hne hndL hIn => by
            have hD := hv.slots_disjoint (i := jlp) (j := l) (by rw [txAccSpecs_length]; exact hjlp) (by rw [txAccSpecs_length]; exact hl) hne
            have hSl := hv.slotsValid l (by rw [txAccSpecs_length]; exact hl); unfold ValidAccSlot at hSl; simp only [hndL, Bool.false_eq_true, ↓reduceIte] at hSl
            have hBndL := accStride_bounds _ hSl.2.2.2.2.2.2.2.2; have hIl := serializeTx_slot_info c metas signers ix progId hB hl hndL
            have hSzEq : ((txAccSpecs c metas signers)[l]'(by rw [txAccSpecs_length]; exact hl)).dataLen.toNat = (c.acctOrEmpty (metas[l]'hl).key).data.size := by
              have hEq := congrArg UInt64.toNat (hSl.2.2.2.2.2.2.2.1.symm.trans hIl.2.2.2.2.2.2.1); have hSm := hB.2.1 (metas[l]'hl) (List.getElem_mem hl)
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hEq; exact hEq
            have hStrL : 88 + (c.acctOrEmpty (metas[l]'hl).key).data.size + 10240 ≤ ((txAccSpecs c metas signers)[l]'(by rw [txAccSpecs_length]; exact hl)).stride.toNat := by unfold SerializedAccSpec.stride; simp only [hndL, Bool.false_eq_true, ↓reduceIte]; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
            have hStr7 : ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).stride.toNat = 8 := by unfold SerializedAccSpec.stride; simp [hDupT]
            rw [hLPEq] at hIn; unfold inSpanNat at hIn; rcases hD with d | d <;> omega
          have hNeIdx : ∀ m a jm', m < n.toNat → UserSecurity.CursorReachableN dex sPre m a → a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm' → m ≠ 7 → jlp ≠ jm' := fun m a jm' hm hR hEq hm7 hEqJ => by
            subst hEqJ; exact cursorReachable_ptr_ne hB hP0 hm (by omega) hm7 hR hCR7 (hEq.trans hLPEq.symm)
          have hNRlp : ¬ R12 liqPfl := by
            have hNe0 := hNotInO jd hjd (hNeIdx 0 dex jd (by omega) hCR0 hDEq (by decide)) hndD
            have hNe1 := hNotInO jm hjm (hNeIdx 1 mkt jm (by omega) hCR1 hMEq (by decide)) hndM
            have hNe2 := hNotInO jp hjp (hNeIdx 2 pfl jp (by omega) hCR2 hPEq (by decide)) hndP
            rintro (hd | hm | hh | hl)
            · exact hNe0 (by rw [← hDEq, hDSz]; unfold inSpanNat at hd ⊢; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hd; omega)
            · exact hNe1 (by rw [← hMEq, hMSz]; unfold inSpanNat at hm ⊢; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hm; omega)
            · exact hNe2 (by rw [← hPEq, hPSz]; unfold inPflHdr4 at hh; unfold inSpanNat; rw [ChainOpSplSwaps.dataPtr_toNat (by omega)] at hh; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
            · have hLN := legPtrAt_toNat hPNW hLt8
              exact hNe2 (by rw [← hPEq, hPSz]; unfold inSpanNat at hl ⊢; rw [hLN, ChainOpSplSwaps.dataPtr_toNat (by omega)] at hl; unfold legByteOff at hl; rw [show PflOff.legStride.toNat = 104 from rfl] at hl; have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega)
          have hMidEqLp : sMid.mem liqPfl = sPre.mem liqPfl := by
            rcases hMidCase with hA | ⟨_, _, hB'⟩
            · exact hA liqPfl hLPLoPre hNRlp
            · have hNeV := hNotInO jv hjv (hNeIdx 5 vp jv (by omega) hCR5 hVEq (by decide)) hndV
              have hNeLT := hNotInO jlt hjlt (hNeIdx 3 liqTok jlt (by omega) hCR3 hLTEq (by decide)) hndLT
              exact hB' liqPfl hLPLoPre hNRlp (fun h => hNeV ⟨by rw [← hVEq]; exact h.1, Nat.lt_of_lt_of_le (hVEq ▸ h.2) (Nat.add_le_add_left (by omega) _)⟩)
                (fun h => hNeLT ⟨by rw [← hLTEq]; exact h.1, Nat.lt_of_lt_of_le (hLTEq ▸ h.2) (Nat.add_le_add_left (by omega) _)⟩)
          have hDupLt : sPre.mem liqPfl ≠ ABI.nonDupMarker := by change sPre.readU8 liqPfl ≠ ABI.nonDupMarker; rw [hLPEq, hS7.1]; exact hS7.2
          exact hDupLt (hMidEqLp.symm.trans ndLPm)
      have hIlp := serializeTx_slot_info c metas signers ix progId hB hjlp hndLP
      have hLPLenPre : sPre.readU64 (liqPfl + ABI.accDataLenOffset) = PflOff.size := by
        have h80 := u64_add_nw (a := liqPfl) (b := ABI.accDataLenOffset) (by rw [hLPEq]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hIlp.2.1; omega)
        exact (readU64_eq_of_memEqRange (by rw [h80, hLPEq]; have : ABI.accDataLenOffset.toNat = 80 := rfl; have := hIlp.2.1; omega) fun y hy => by
          have hyIn : inSpanNat liqPfl 88 y := by unfold inSpan at hy; rw [h80] at hy; unfold inSpanNat; have : ABI.accDataLenOffset.toNat = 80 := rfl; have : (8 : UInt64).toNat = 8 := rfl; omega
          have hNRy := hNotR12Hdr liqPfl hRLP (by rw [hLPEq]; exact hIlp.2.2.1) y hyIn
          rcases hMidCase with hA | ⟨_, _, hB'⟩
          · exact hA y (by unfold inSpanNat at hyIn; rw [hLPEq] at hyIn; have := hIlp.1; omega) hNRy
          · have hDTV := (hWf n dex ixS' pid' hP0).2 liqPfl vp hRLP hRV (by rw [hLPEq]; exact hIlp.2.2.1) ndV (cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR7 hCR5)
            have hDTLT := (hWf n dex ixS' pid' hP0).2 liqPfl liqTok hRLP hRLT (by rw [hLPEq]; exact hIlp.2.2.1) ndLT (cursorReachable_ptr_ne hB hP0 (by omega) (by omega) (by decide) hCR7 hCR3)
            have h10k : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
            exact hB' y (by unfold inSpanNat at hyIn; rw [hLPEq] at hyIn; have := hIlp.1; omega) hNRy (fun h => by unfold inSpanNat at hyIn h; rcases hDTV.2 with d | d <;> omega) (fun h => by unfold inSpanNat at hyIn h; rcases hDTLT.2 with d | d <;> omega)).symm.trans hLPLenM
      have hLPSz := slot_size_of_readU64 hB hjlp hndLP (hLPEq ▸ hLPLenPre)
      have hLPNW : (AccountView.dataPtr liqPfl).toNat + PflOff.size.toNat < 2 ^ 64 := by
        rw [hLPEq, dataPtr_toNat_of_lt (by have := hIlp.2.1; omega), ← hLPSz]; have := hIlp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      obtain ⟨liqSlot, a15, ha15, k1⟩ := bind_ok_elim k1
      have hLSl := ChainOpSplSwaps.findOrAllocLegSlot_lt_max ha15
      -- `findOrAllocLegSlot` and `cfs_op12_mode1_after_alloc` only touch `R12 ∪ inPflHdr4 liqPfl ∪ leg[liqSlot]` (NEVER `owner`, `dataLen`, `magic`!)
      let R12M1 : UInt64 → Prop := fun y => R12 y ∨ inPflHdr4 (AccountView.dataPtr liqPfl) y ∨ inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat y
      have ⟨_, _, hLe15, hDr15, hM15⟩ : a15.cpiHandler = sMid.cpiHandler ∧ a15.callerProgramId = sMid.callerProgramId ∧ a15.stackSp.toNat ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ a15.stackSp.toNat ∧ (∀ y, ACC_MEM_LO.toNat ≤ y.toNat → ¬ inPflHdr4 (AccountView.dataPtr liqPfl) y → ¬ inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat y → a15.mem y = sMid.mem y) := by
        -- Prove directly from `Program.findOrAllocLegSlot` (allocates `liqSlot` and writes ONLY `leg[liqSlot]` + `PflOff.legCount ∈ inPflHdr4`)!
        unfold Program.findOrAllocLegSlot at ha15
        obtain ⟨ex, b1, hb1, kb1⟩ := bind_ok_elim ha15; rw [UserSecurity.findLegLoop_ok_pure _ _ _ hb1] at kb1
        by_cases hEx : ex < MAX_LEGS
        · simp only [hEx, ↓reduceIte] at kb1; obtain ⟨_, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [(UserSecurity.requireKeyEq_ok_pure hb2).1] at kb2; cases kb2; exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ _ _ => rfl⟩
        · simp only [hEx, ↓reduceIte] at kb1
          obtain ⟨cnt, b2, hb2, kb2⟩ := bind_ok_elim kb1; rw [(UserSecurity.loadU8_ok_pure hb2).2] at kb2
          obtain ⟨em, b3, hb3, kb3⟩ := bind_ok_elim kb2; rw [UserSecurity.findEmptySlotLoop_ok_pure _ _ hb3] at kb3
          obtain ⟨_, b4, hb4, kb4⟩ := bind_ok_elim kb3; have ⟨hEmB, hsb4⟩ := UserSecurity.require_ok_elim hb4; rw [hsb4] at kb4
          have hEmLt : em.toNat < MAX_LEGS.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hEmB)
          have hEmEq : liqSlot = em := by
            obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4
            obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4
            obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4
            obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; obtain ⟨_, _, _, kb4⟩ := bind_ok_elim kb4; cases kb4; rfl
          subst hEmEq
          have hLNw := legPtrAt_nw hLPNW hLSl
          have hPHdrNw : (AccountView.dataPtr liqPfl).toNat + PflOff.headerSize.toNat ≤ 2 ^ 64 := by have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; omega
          let RA : UInt64 → Prop := fun y => inPflHdr4 (AccountView.dataPtr liqPfl) y ∨ inSpanNat (Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot) PflOff.legStride.toNat y
          have hAlloc : CpiFreeSpec RA 0 (do
              let lp := Program.legPtrAt (AccountView.dataPtr liqPfl) liqSlot
              storeU8 lp LegOff.active 1; storeU8 lp LegOff.side SIDE_FLAT; storeU64 lp LegOff.marketId mid
              pubkeyCopy (lp + LegOff.market) (AccountView.keyPtr mkt); storeU64 lp LegOff.rawBasis 0; storeU64 lp LegOff.entryK K_ZERO
              storeU64 lp LegOff.posPnl 0; storeU64 lp LegOff.cachedMm 0; storeU64 lp LegOff.cachedIm 0
              storeU64 lp LegOff.lastRefreshSlot 0; storeU64 lp LegOff.lockedMm 0
              storeU8 (AccountView.dataPtr liqPfl) PflOff.legCount (cnt + 1); pure liqSlot) :=
            cfs_have <|
            cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU8_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_pubkeyCopy_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU64_in (sz := PflOff.legStride.toNat) (Nat.le_of_lt hLNw) (by decide) fun _ => Or.inr) fun _ =>
            cfs_bind0 (cfs_storeU8_hdr4 hPHdrNw (by decide) fun _ => Or.inl) fun _ => cfs_pure _
          have ⟨c, cp, le, dr, m⟩ := hAlloc.2 sMid liqSlot a15 (Nat.zero_le _) hSpMHi kb4
          exact ⟨c, cp, le, by omega, fun y hy h1 h2 => m y hy (fun h => h.elim h1 h2)⟩
      have ⟨_, _, _, _, hMPost⟩ := (cfs_op12_mode1_after_alloc (R := R12M1) hDNW hMNW hPNW hLPNW hLt8 hLSl
        (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr (Or.inl h)))
        (fun _ h => Or.inl (Or.inr (Or.inr (Or.inl h)))) (fun _ h => Or.inl (Or.inr (Or.inr (Or.inr h))))
        (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr h))).2 a15 () sPost (by omega) (by omega) k1
      have hNLL := hNotHdrLeg j jlp hj hjlp hnd hndLP hkj hLPSz liqSlot hLSl x hx
      have hNR12M1 : ¬ R12M1 x := by rintro (h | h | h); exact hNR12 h; exact hNLL.1 (hLPEq ▸ h); exact hNLL.2 (hLPEq ▸ h)
      exact ((hMPost x hxLo hNR12M1).trans (hM15 x hxLo (fun h => hNLL.1 (hLPEq ▸ h)) (fun h => hNLL.2 (hLPEq ▸ h)))).trans hMidX
    · simp only [hMode1, Bool.false_eq_true, ↓reduceIte] at kPost
      have ⟨_, _, _, _, hMPost⟩ := (cfs_op12_mode0 (R := R12) hMNW hPNW hLt8
        (fun _ h => Or.inr (Or.inl h)) (fun _ h => Or.inr (Or.inr (Or.inl h))) (fun _ h => Or.inr (Or.inr (Or.inr h)))).2
        sMid () sPost (by omega) hSpMHi kPost
      exact (hMPost x hxLo hNR12).trans hMidX
  simp only [h12, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h13 : (op == IxOp.clearDeadLeg) = true
  · simp only [h13, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, _, hFr⟩ :=
      op13_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNL := hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz sl hSlLt x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
      hNL.1 hNL.2
  simp only [h13, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h14 : (op == IxOp.startWindDown) = true
  · simp only [h14, ↓reduceIte] at k
    obtain ⟨mkt, _, _, _, hP2, _, _, hMLen, _, _, hBody⟩ := UserSecurity.compiled_op14_startWindDown_spec (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) k
    obtain ⟨_, hP0, _, hRM, _⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).1; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
    exact hFr x hxLo (fun hEq => hNM (by have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
      (fun hIn => hNM (by have h128 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.windDownSlot) (by have : MktOff.windDownSlot.toNat = 128 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold UserSecurity.inSpan at hIn; rw [h128] at hIn; unfold inSpanNat; have : MktOff.windDownSlot.toNat = 128 := rfl; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
  simp only [h14, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h15 : (op == IxOp.forceClosePair) = true
  · simp only [h15, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pflL, pflS, _, _, slL, slS, hP0, hRD, hRM, hRL, hRS, ndD, ndM, ndL, ndS, hDLen, hMLen, hLLen, hSLen, hLLt, hSLt, _, _, hFr⟩ :=
      op15_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jl, hjl, rfl, _, hndLFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRL
    obtain ⟨js, hjs, rfl, _, hndSFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRS
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndS := hndSFn ndS
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hLSz := slot_size_of_readU64 hB hjl hndL hLLen; have hSSz := slot_size_of_readU64 hB hjs hndS hSLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNL := hNotHdrLeg j jl hj hjl hnd hndL hkj hLSz slL hLLt x hx; have hNS := hNotHdrLeg j js hj hjs hnd hndS hkj hSSz slS hSLt x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
      hNL.1 hNS.1 hNL.2 hNS.2
  simp only [h15, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h16 : (op == IxOp.resolveMarket) = true
  · simp only [h16, ↓reduceIte] at k
    obtain ⟨dex, mkt, _, _, hP2, _, hDLen, _, _, hMLen, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op16_resolveMarket_spec_ext k
    obtain ⟨_, hP0, _, hRD, hRM⟩ := UserSecurity.parseStrict2_reach hP2
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndD := hndDFn (ChainLift.parseStrict2_nonDup hP2).1; have hndM := hndMFn (ChainLift.parseStrict2_nonDup hP2).2
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hNeDM : jd ≠ jm := fun h => by subst h; rw [hDSz] at hMSz; exact absurd hMSz (by decide)
    have hId := serializeTx_slot_info c metas signers ix progId hB hjd hndD; have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hDisjDM : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) MktOff.size := by
      have hD := slot_disj_span_of_ne (progId := progId) hB hjd hjm hNeDM hndD hndM
      rw [UserSecurity.spansDisjoint, dataPtr_toNat_of_lt (by have := hId.2.1; omega), dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hDSz, ← hMSz]; rcases hD with d | d; left; omega; right; omega
    have hFr := (hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide))
      (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide)) hDisjDM).2.2.2.2.2.2.2.2.2.2.2.1
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
  simp only [h16, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h17 : (op == IxOp.claimResolved) = true
  · simp only [h17, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, pfl, _, _, sl, hP0, hRD, hRM, hRP, ndD, ndM, ndP, hDLen, hMLen, hPLen, hSlLt, _, hFr⟩ :=
      op17_pfl_leg_frame (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRP
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNL := hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz sl hSlLt x hx
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega))
      hNL.1 hNL.2
  simp only [h17, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h18 : (op == IxOp.tombstoneMarket) = true
  · simp only [h18, ↓reduceIte] at k
    obtain ⟨mkt, _, _, hP1, _, hMLen, _, _, _, _, _, _, _, hBody⟩ := UserSecurity.compiled_op18_tombstoneMarket_spec k
    obtain ⟨_, hP0, hRM⟩ := UserSecurity.parseStrict1_reach hP1
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    have hndM := hndMFn (ChainLift.parseStrict1_nonDup hP1); have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    obtain ⟨_, _, _, _, _, _, _, _, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide))
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj x hx; have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNM := not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
    exact hFr x fun hEq => hNM (by have h4 := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.status) (by have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega); unfold inSpanNat; rw [hEq, h4]; have : MktOff.status.toNat = 4 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
  simp only [h18, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h19 : (op == IxOp.closeAccount) = true
  · simp only [h19, ↓reduceIte] at k
    obtain ⟨acc, auth, destRaw, dest, _, _, sz, hP3, hResDup, _, _, hSzLe, hKind, hBody⟩ := UserSecurity.compiled_op19_closeAccount_spec k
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
      subst s'
      by_cases hnd : (b == ABI.nonDupMarker) = true
      · simp only [hnd, ↓reduceIte] at hResDup; cases hResDup; exact ⟨hRDestRaw, by rw [← hbe]; exact beq_iff_eq.mp hnd⟩
      · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at hResDup; obtain ⟨_, _, hReq, hResDup⟩ := bind_ok_elim hResDup; rw [(UserSecurity.require_ok_elim hReq).2] at hResDup; cases hResDup; exact ⟨hRAuth, ndAuth⟩
    obtain ⟨ja, hja, rfl, _, hndAFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRAcc
    obtain ⟨jdst, hjdst, rfl, _, hndDstFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDest
    have hndA := hndAFn ndAcc; have hndDst := hndDstFn ndDest
    have hIa := serializeTx_slot_info c metas signers ix progId hB hja hndA; have hIdst := serializeTx_slot_info c metas signers ix progId hB hjdst hndDst
    have hSzLeC : sz.toNat ≤ (c.acctOrEmpty (metas[ja]'hja).key).data.size := by
      have hSm := hB.2.1 (metas[ja]'hja) (List.getElem_mem hja)
      rwa [hIa.2.2.2.2.2.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have : ABI.accStrideRoundAdd.toNat = 10343 := rfl; omega)] at hSzLe
    have hDisjADst : UserSecurity.spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja)) sz (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst + ABI.accLamportsOffset) 8 := by
      have hD := slot_disj_span_of_ne (progId := progId) hB hja hjdst (fun h => by subst h; exact hAccNeDestK rfl) hndA hndDst
      have hPDa := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) ja) (by have := hIa.2.1; omega)
      have hL72 := u64_add_nw (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdst) (b := ABI.accLamportsOffset) (by have := hIdst.2.1; have : ABI.accLamportsOffset.toNat = 72 := rfl; omega)
      unfold UserSecurity.spansDisjoint; rw [hPDa, hL72]; have : ABI.accLamportsOffset.toNat = 72 := rfl; have : (8 : UInt64).toNat = 8 := rfl; rcases hD with d | d; left; omega; right; omega
    obtain ⟨_, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hja hndA (sz := sz) hSzLeC)
      (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjdst hndDst (sz := 0) (Nat.zero_le _)) hDisjADst
    intro j hj hnd hkj x hx; have ⟨_, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    have hNeA : j ≠ ja := fun h => by
      subst h; have hMC := hMagC j hj hnd hkj
      rcases hKind with ⟨hM, _⟩ | ⟨hM, _⟩ | ⟨hM, _⟩
      · exact absurd (hMC.symm.trans hM) (by decide)
      · exact absurd (hMC.symm.trans hM) (by decide)
      · exact absurd (hMC.symm.trans hM) (by decide)
    exact hFr x (not_in_other_slot_data (progId := progId) (szJ := sz.toNat) hB hj hja hNeA hnd hndA hxIn (by omega))
      (pfl_prot_not_lamports (progId := progId) hB hj hja hnd hndA (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx))
      (pfl_prot_not_lamports (progId := progId) hB hj hjdst hnd hndDst (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx))
  simp only [h19, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h20 : (op == IxOp.sweepSurplus) = true
  · simp only [h20, ↓reduceIte] at k
    obtain ⟨_, dex, fvTok, vp, _, _, hP0, hRD, hRFV, hRV, ndD, ndFV, ndV, hDLen, _, hVO, hFVO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op20_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jf, hjf, rfl, _, hndFFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRFV
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndF := hndFFn ndFV; have hndV := hndVFn ndV; have hDSz := slot_size_of_readU64 hB hjd hndD hDLen
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjf (hNeSplSlot j jf hj hjf hndF hkj hFVO) hnd hndF hxIn (by omega))
  simp only [h20, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h21 : (op == IxOp.claimReward) = true
  · simp only [h21, ↓reduceIte] at k
    obtain ⟨_, dex, mkt, dTok, vp, _, _, hP0, hRD, hRM, hRDT, hRV, ndD, ndM, ndDT, ndV, hDLen, hMLen, _, _, hVO, hDTO, _, _, _, _, hFr, _⟩ :=
      ChainOpSplSwaps.op21_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _) hWf k
    obtain ⟨jd, hjd, rfl, _, hndDFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRD
    obtain ⟨jm, hjm, rfl, _, hndMFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRM
    obtain ⟨jdt, hjdt, rfl, _, hndDTFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRDT
    obtain ⟨jv, hjv, rfl, _, hndVFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 hRV
    have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV
    have hDSz := slot_size_of_readU64 hB hjd hndD hDLen; have hMSz := slot_size_of_readU64 hB hjm hndM hMLen
    have hIm := serializeTx_slot_info c metas signers ix progId hB hjm hndM
    have hMNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)).toNat + MktOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIm.2.1; omega), ← hMSz]; have := hIm.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    intro j hj hnd hkj x hx; have ⟨hxLo, hxIn⟩ := pfl_prot_in_slot (progId := progId) hB hj hnd (hSzP j hj hkj) (slotB := 0) (by decide) (hToProt hx)
    exact hFr x hxLo (not_in_other_slot_data (progId := progId) (szJ := DexOff.size.toNat) hB hj hjd (fun h => by subst h; have := hSzP j hj hkj; rw [this] at hDSz; exact absurd hDSz (by decide)) hnd hndD hxIn (by rw [hDSz]; omega))
      (fun h => not_in_other_slot_data (progId := progId) (szJ := MktOff.size.toNat) hB hj hjm (fun hEq => by subst hEq; have := hSzP j hj hkj; rw [this] at hMSz; exact absurd hMSz (by decide)) hnd hndM hxIn (by rw [hMSz]; omega)
        (by have hOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) (b := MktOff.rewardAccrued) (by have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega)
            unfold inSpanNat at h ⊢; rw [hOff] at h; have : MktOff.rewardAccrued.toNat = 360 := rfl; have : MktOff.size.toNat = 416 := rfl; omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjv (hNeSplSlot j jv hj hjv hndV hkj hVO) hnd hndV hxIn (by omega))
      (not_in_other_slot_full (progId := progId) (szJ := 253) hB hj hjdt (hNeSplSlot j jdt hj hjdt hndDT hkj hDTO) hnd hndDT hxIn (by omega))
  simp only [h21, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h22 : (op == IxOp.setPortfolioMatcher) = true
  · simp only [h22, ↓reduceIte] at k
    obtain ⟨n, pfl, _, _, _, hP0, hn2, _, _, _, hPLen, _, _, hBody⟩ := UserSecurity.compiled_op22_setPortfolioMatcher_spec k
    have ndP : sPre.mem pfl = ABI.nonDupMarker := by
      unfold Program.handleSetPortfolioMatcher at k
      obtain ⟨⟨_, _, _, _⟩, s0', hp0, k0⟩ := bind_ok_elim k; have _ := UserSecurity.parseIxOnly_ok_pure hp0; subst s0'; rw [hP0] at hp0; cases hp0
      obtain ⟨_, a1, ha1, k0⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim ha1).2] at k0
      obtain ⟨_, a2, ha2, k0⟩ := bind_ok_elim k0; rw [UserSecurity.nextCursor_ok_pure ha2] at k0
      obtain ⟨_, _, ha3, _⟩ := bind_ok_elim k0; exact (ChainOpSplSwaps.perc_requireNonDup_ok ha3).1
    obtain ⟨jp, hjp, rfl, _, hndPFn⟩ := ChainCommit.serializeTx_accInTx_idx c metas signers ix progId hB hP0 ⟨0, by omega, .zero⟩
    have hndP := hndPFn ndP; have hPSz := slot_size_of_readU64 hB hjp hndP hPLen
    obtain ⟨_, _, hFr⟩ := hBody (serializeTx_nonDup_validAccBuf c metas signers ix progId hB hjp hndP (sz := PflOff.size) (by rw [hPSz]; decide))
    have hIp := serializeTx_slot_info c metas signers ix progId hB hjp hndP
    have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)).toNat + PflOff.size.toNat < 2 ^ 64 := by rw [dataPtr_toNat_of_lt (by have := hIp.2.1; omega), ← hPSz]; have := hIp.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
    have hMcOff := u64_add_nw (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp)) (b := PflOff.matcherCtx) (by have : PflOff.matcherCtx.toNat = 112 := rfl; have : PflOff.size.toNat = 976 := rfl; omega)
    intro j hj hnd hkj x hx; refine hFr x fun hMc => (hNotHdrLeg j jp hj hjp hnd hndP hkj hPSz 0 (by decide) x hx).1 ?_
    unfold UserSecurity.inSpan at hMc; rw [hMcOff] at hMc; unfold inPflHdr4
    have : PflOff.matcherCtx.toNat = 112 := rfl; have : (32 : UInt64).toNat = 32 := rfl; have : PflOff.headerSize.toNat = 144 := rfl; omega
  simp only [h22, Bool.false_eq_true, ↓reduceIte] at k
  by_cases h23 : (op == IxOp.tradeWithMatcher) = true
  · simp only [h23, ↓reduceIte] at k
    exact absurd k (ChainBridge.op23_defaultCpi_fails hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; exact Nat.le_refl _))
  · simp only [h23, Bool.false_eq_true, ↓reduceIte] at k; cases k

/-- Helper: extract `Program.handleTradeWithMatcher` from `Program.dispatch` when `ix[0] = IxOp.tradeWithMatcher`. -/
theorem dispatch_op23_eq_handleTradeWithMatcher
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    Program.handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost := by
  unfold Program.dispatch at hDisp
  obtain ⟨⟨n0, acc0, ixS, pid0⟩, s0, h0, k0⟩ := bind_ok_elim hDisp; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k1⟩ := bind_ok_elim k0; rw [(UserSecurity.require_ok_elim h1).2] at k1
  obtain ⟨op, s2, h2, k2⟩ := bind_ok_elim k1; have ⟨hop, _⟩ := UserSecurity.loadU8_ok_pure h2; subst s2
  have hRes := serializeTx_resets_runtime c metas signers ix progId
  have hSwapDef : { serializeTxWithCpi c metas signers ix progId hCpi with cpiHandler := defaultCpiHandler } =
      serializeTx c metas signers ix progId := by
    change { serializeTx c metas signers ix progId with cpiHandler := defaultCpiHandler } = serializeTx c metas signers ix progId
    cases hS : serializeTx c metas signers ix progId; simp [hS] at hRes; simp [hRes.2.2.1]
  have h0' : Input.parseIxOnly ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok (n0, acc0, ixS, pid0) (serializeTx c metas signers ix progId) := by
    have h1 := (ChainOpSwap.cfs_parseIxOnly (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler (serializeTxWithCpi c metas signers ix progId hCpi) _ _ h0
    rwa [hSwapDef] at h1
  rw [LeanSVM.Verify.ValidSerializedInput.parseIxOnly_valid (serializeTx_valid_input c metas signers ix progId hB.1 hB.2.1 hB.2.2)] at h0'
  cases h0'
  have hop23 : op = IxOp.tradeWithMatcher := by
    rw [hop]; change (serializeTx c metas signers ix progId).mem _ = _
    simpa [u64_add_0] using (serializeTx_ix_byte c metas signers ix progId hB.2.2 (i := 0) (by omega)).trans hOp23.2
  rw [hop23] at k2
  simpa [IxOp.initDex, IxOp.updateCreateFee, IxOp.createMarket, IxOp.updateMarketAuth, IxOp.updateOracle,
    IxOp.initPortfolio, IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
    IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown, IxOp.forceClosePair,
    IxOp.resolveMarket, IxOp.claimResolved, IxOp.tombstoneMarket, IxOp.closeAccount, IxOp.sweepSurplus,
    IxOp.claimReward, IxOp.setPortfolioMatcher, IxOp.tradeWithMatcher] using k2

private theorem p1_closedPfl_absorbing_op23
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey : Pubkey} {pA : ChainAcct} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicy progId hCpi)
    (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (hOld : c.accts pKey = some pA) (hClosed : ChainPflClosed progId pA)
    (hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∃ pA', (commitTx c metas signers sPost).accts pKey = some pA' ∧ ChainPflClosed progId pA' := by
  have hCall := dispatch_op23_eq_handleTradeWithMatcher hB hOp23 hDisp
  obtain ⟨jtp, jlp, hjtp, hjlp, hndTp, hndLp, _, _, _, _, hTpMag, hLpMag, hPres⟩ := op23_matcher_p1_frame hB hPol hCall
  obtain ⟨a', hA', hOwn', hSz', hBytes⟩ := commitTx_acct_bytes_of_slot_agree c metas signers ix progId sPost pKey pA (fun i => i < 4) hB hOld fun j hj hkj hnd => by
    have hOwnJ : (c.acctOrEmpty (metas[j]'hj).key).owner = progId := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hClosed.1
    have hSzJ : (c.acctOrEmpty (metas[j]'hj).key).data.size = PflOff.size.toNat := by unfold Chain.acctOrEmpty; rw [hkj, hOld]; exact hClosed.2.1
    have ⟨hO, hL, hOut, _⟩ := hPres j hj hnd hOwnJ hSzJ
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hMagJ : (serializeTx c metas signers ix progId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = MAGIC_CLOSED := by
      have hD0 : ∀ t, t < 4 → (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat t) = byteArrayRead pA.data t := fun t ht => by
        have h := hIj.2.2.2.2.2.2.2.2.2 t (by unfold Chain.acctOrEmpty; rw [hkj, hOld, hClosed.2.1]; have : PflOff.size.toNat = 976 := rfl; omega)
        unfold Chain.acctOrEmpty at h; rw [hkj, hOld] at h; exact h
      unfold SvmState.readU32; have hM := hClosed.2.2; unfold byteArrayReadU32 at hM
      have h0' : (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = byteArrayRead pA.data 0 := by simpa [u64_add_0] using hD0 0 (by decide)
      have h1' : (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 1) = byteArrayRead pA.data 1 := hD0 1 (by decide)
      have h2' : (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 2) = byteArrayRead pA.data 2 := hD0 2 (by decide)
      have h3' : (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 3) = byteArrayRead pA.data 3 := hD0 3 (by decide)
      rw [h0', h1', h2', h3']; exact hM
    have hNT : j ≠ jtp := fun h => by subst h; exact absurd (hMagJ.symm.trans hTpMag) (by decide)
    have hNL : j ≠ jlp := fun h => by subst h; exact absurd (hMagJ.symm.trans hLpMag) (by decide)
    refine ⟨hO, hL, fun i hi _ => ?_⟩
    have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
    have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hDN]; have := hIj.2.1; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; rw [hClosed.2.1] at hi; have : PflOff.size.toNat = 976 := rfl; omega)
    exact hOut hNT hNL _ ⟨by omega, by rw [hClosed.2.1] at hi; omega⟩
  have hMag' : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED := by
    unfold byteArrayReadU32
    rw [hBytes 0 (by rw [hClosed.2.1]; decide) (by decide), hBytes 1 (by rw [hClosed.2.1]; decide) (by decide),
        hBytes 2 (by rw [hClosed.2.1]; decide) (by decide), hBytes 3 (by rw [hClosed.2.1]; decide) (by decide)]
    exact hClosed.2.2
  exact ⟨a', hA', hOwn'.trans hClosed.1, hSz'.trans hClosed.2.1, hMag'⟩

/-- Lift `PflLegOrClosePres` through `commitTx`: either `pKey` stays `ChainPflActive` with
    `ChainLegBitIdentical c (commitTx ...) pKey slotB`, OR `pKey` transitions to `ChainPflClosed`! -/
private theorem commitTx_pfl_leg_or_closed_of_pres
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {progId pKey : Pubkey} {pA : ChainAcct} {slotB : Nat} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOld : c.accts pKey = some pA) (hAct : ChainPflActive progId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hPres : PflLegOrClosePres c metas signers ix progId pKey slotB sPost) :
    ∃ pA', (commitTx c metas signers sPost).accts pKey = some pA' ∧
      ((ChainPflActive progId pA' ∧ ChainLegBitIdentical c (commitTx c metas signers sPost) pKey slotB) ∨
       ChainPflClosed progId pA') := by
  by_cases hWrt : metaIsWritable metas pKey = true
  · obtain ⟨j, hj, hkj, hnd, _⟩ := commitTx_writable_slot c metas signers sPost hWrt
    have ⟨hO, hL, hCase⟩ := hPres j hj hnd hkj
    obtain ⟨a', hA', hOwn', hSz', _, hByte', _, hU32', _, _⟩ :=
      commitTx_writable_slot_read c metas signers ix progId sPost pKey pA hB hOld j hj hkj hnd hWrt hO hL
    have hIj := serializeTx_slot_info c metas signers ix progId hB hj hnd
    have hOr : c.acctOrEmpty (metas[j]'hj).key = pA := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
    rcases hCase with hKeep | hClosed
    · have hDN := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by have := hIj.2.1; omega)
      have hPNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)).toNat + PflOff.size.toNat < 2 ^ 64 := by
        rw [hDN]; have := hIj.2.1; rw [hOr, hAct.2.1] at this; have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega
      have hSlU : (UInt64.ofNat slotB).toNat = slotB := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by have : MAX_LEGS.toNat = 8 := rfl; omega)
      have hLpN := legPtrAt_toNat hPNW (slotIdx := UInt64.ofNat slotB) (by rw [hSlU]; exact hSlotB)
      rw [hSlU] at hLpN
      have hByteEq : ∀ i, i < pA.data.size → (i < 4 ∨ (legByteOff slotB ≤ i ∧ i < legByteOff slotB + PflOff.legStride.toNat)) →
          byteArrayRead a'.data i = byteArrayRead pA.data i := fun i hi hiP => by
        rw [hByte' i hi]
        have hAdd := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (k := i) (by rw [hAct.2.1] at hi; omega)
        have hEqMem : sPost.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) =
            (serializeTx c metas signers ix progId).mem (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + UInt64.ofNat i) :=
          hKeep _ (hiP.elim (fun h4 => Or.inl ⟨by omega, by omega⟩) (fun ⟨h1, h2⟩ => Or.inr ⟨by rw [hLpN]; omega, by rw [hLpN]; omega⟩))
        rw [hEqMem]; have hb := hIj.2.2.2.2.2.2.2.2.2 i (by rw [hOr]; exact hi); rw [hOr] at hb; exact hb
      have hMag' : byteArrayReadU32 a'.data 0 = MAGIC_PORTFOLIO := by
        unfold byteArrayReadU32
        rw [hByteEq 0 (by rw [hAct.2.1]; decide) (Or.inl (by decide)), hByteEq 1 (by rw [hAct.2.1]; decide) (Or.inl (by decide)),
            hByteEq 2 (by rw [hAct.2.1]; decide) (Or.inl (by decide)), hByteEq 3 (by rw [hAct.2.1]; decide) (Or.inl (by decide))]
        exact hAct.2.2
      have hLegId : ChainLegBitIdentical c (commitTx c metas signers sPost) pKey slotB := fun off hoff => by
        unfold Chain.acctOrEmpty; rw [hA', hOld]
        have hLt : legByteOff slotB + off < pA.data.size := by
          rw [hAct.2.1]; unfold legByteOff; rw [show PflOff.legStride.toNat = 104 from rfl] at hoff ⊢
          have : PflOff.headerSize.toNat = 144 := rfl; have : PflOff.size.toNat = 976 := rfl; have : MAX_LEGS.toNat = 8 := rfl; omega
        exact hByteEq _ hLt (Or.inr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hoff _⟩)
      exact ⟨a', hA', Or.inl ⟨⟨hOwn'.trans hAct.1, hSz'.trans hAct.2.1, hMag'⟩, hLegId⟩⟩
    · have hMagC : byteArrayReadU32 a'.data 0 = MAGIC_CLOSED := by
        have h := hU32' 0 (by rw [hAct.2.1]; decide)
        rw [show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at h; exact h.trans hClosed
      exact ⟨a', hA', Or.inr ⟨hOwn'.trans hAct.1, hSz'.trans hAct.2.1, hMagC⟩⟩
  · have hRO := commitTx_readOnly_eq c metas signers sPost (Bool.eq_false_iff.mpr hWrt)
    exact ⟨pA, by rw [hRO, hOld], Or.inl ⟨hAct, fun _ _ => by unfold Chain.acctOrEmpty; rw [hRO]⟩⟩

/-! ### Exported P1 Trace-Level Rug Isolation (`OtherMarketBoundedStep` / `OtherMarketBoundedTrace` & Headlines) -/

/-- A single `PercolatorBoundedStep` that does NOT pass market `mktB` (`∀ m ∈ metas, m.key ≠ mktB`),
    modeling arbitrary activity on OTHER markets (including rugpulls, ADL bankruptcies, liquidations,
    trades, external PropAMM matchers, ticks, and external transactions on arbitrary unrelated programs). -/
inductive OtherMarketBoundedStep (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktB : Pubkey) : Chain → Chain → Prop where
  | tick {c₁ c₂ : Chain} (hSlot : c₁.slot.toNat ≤ c₂.slot.toNat) (hAccts : c₂.accts = c₁.accts) :
      OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁ c₂
  | externalTx {c₁ c₂ : Chain}
      (hProgOwned : ∀ (k : Pubkey) (a : ChainAcct), c₁.accts k = some a → a.owner = df.percProgId →
        ∃ lam', a.lamports.toNat ≤ lam'.toNat ∧ c₂.accts k = some { a with lamports := lam' })
      (hNoFakeProg : ∀ (k : Pubkey) (a' : ChainAcct),
        (∀ a, c₁.accts k = some a → a.owner ≠ df.percProgId) → c₂.accts k = some a' → a'.owner = df.percProgId →
        ∀ i, i < a'.data.size → byteArrayRead a'.data i = 0)
      (hSplAuth : ∀ (k : Pubkey) (a : ChainAcct), c₁.accts k = some a → a.isInitSplTokenV1 →
        ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splOwner →
        (a.splDelegateOpt = 0 ∨ ExternalCannotSign tcb.isOffCurve (fun x => x = df.vaultPdaKey) allowedSigners a.splDelegate) →
        ∃ a', c₂.accts k = some a' ∧ a'.isInitSplTokenV1 ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
          a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splDelegate = a.splDelegate ∧ a'.splIsNative = a.splIsNative ∧
          a.splAmount.toNat ≤ a'.splAmount.toNat)
      (hSlot : c₁.slot.toNat ≤ c₂.slot.toNat) :
      OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁ c₂
  | targetTx {c₁ : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ∀ k, k ∈ signers → allowedSigners k ∧ ¬ tcb.isOffCurve k)
      (hBounds : AgaveTxBounds c₁ metas signers ix)
      (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB) :
      OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁
        (executeChainTxn c₁ df.percProgId Program.dispatch metas signers ix)
  | inboundCpi {c₁ : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hBounds : AgaveTxBounds c₁ metas signers ix)
      (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB) :
      OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁
        (executeChainTxn c₁ df.percProgId Program.dispatch metas signers ix)
  | matcherTx {c₁ : Chain} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicy df.percProgId hCpi)
      (hOp23 : 1 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.tradeWithMatcher)
      (hSign : ExtendedSignerOk tcb.isOffCurve allowedSigners allowedInboundPdas signers)
      (hBounds : AgaveTxBounds c₁ metas signers ix)
      (hNoMktB : ∀ m ∈ metas, m.key ≠ mktB) :
      OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁
        (executeChainTxnWithCpi c₁ df.percProgId Program.dispatch metas signers ix hCpi)

/-- Every `OtherMarketBoundedStep` is a genuine `ChainBridge.PercolatorBoundedStep`. -/
theorem OtherMarketBoundedStep.toBoundedStep {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktB : Pubkey} {c₁ c₂ : Chain}
    (h : OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁ c₂) :
    PercolatorBoundedStep df tcb allowedSigners allowedInboundPdas c₁ c₂ := by
  cases h with
  | tick hS hA => exact .tick hS hA
  | externalTx hP hN hSp hS => exact .externalTx hP hN hSp hS
  | targetTx metas signers ix hSign hB _ => exact .targetTx metas signers ix hSign hB
  | inboundCpi metas signers ix hSign hB _ => exact .inboundCpi metas signers ix hSign hB
  | matcherTx metas signers ix hCpi hPol hOp23 hSign hB _ => exact .matcherTx metas signers ix hCpi hPol hOp23 hSign hB

/-- A multi-transaction `PercolatorBoundedTrace` restricted to steps that do NOT pass market `mktB`.
    Every `OtherMarketBoundedTrace` embeds directly into `ChainBridge.PercolatorBoundedTrace` via `.toBoundedTrace`. -/
inductive OtherMarketBoundedTrace (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (allowedSigners allowedInboundPdas : Pubkey → Prop) (mktB : Pubkey) : Chain → Chain → Prop where
  | refl {c : Chain} : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c c
  | step {c₁ c₂ c₃ : Chain}
      (hPre : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₁ c₂)
      (hStep : OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₂ c₃) :
      OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₁ c₃

/-- Every `OtherMarketBoundedTrace` is a genuine `ChainBridge.PercolatorBoundedTrace`. -/
theorem OtherMarketBoundedTrace.toBoundedTrace {df : DeploymentFacts} {vaultBump : UInt8}
    {tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump}
    {allowedSigners allowedInboundPdas : Pubkey → Prop} {mktB : Pubkey} {c₀ cₙ : Chain}
    (h : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₀ cₙ) :
    PercolatorBoundedTrace df tcb allowedSigners allowedInboundPdas c₀ cₙ := by
  induction h with
  | refl => exact .refl _
  | step _ hStep ih => exact .step ih hStep.toBoundedStep

/-- **P1 Single-Step Rug Isolation (`p1_step_other_market_never_raids_leg_lockedMm`)**:
    Across ANY single `OtherMarketBoundedStep` (`tick`, `externalTx`, `targetTx`, `inboundCpi`,
    or `matcherTx` with ANY `CpiPolicy` external PropAMM) that does not touch `mktB`:
    if portfolio `pKey` holds an active leg `slotB` on `mktB`, then EITHER `pKey` stays active
    with ALL 104 bytes of `leg[slotB]` (`lockedMm`, `posPnl`, `rawBasis`, `entryK`, `cachedMm`,
    `cachedIm`, `active`, `side`, `market`) 100% BIT-IDENTICAL, OR `pKey` was closed via Op 19! -/
theorem p1_step_other_market_never_raids_leg_lockedMm
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {pKey mktB : Pubkey} {pA : ChainAcct} {slotB : Nat} {c₁ c₂ : Chain}
    (hOld : c₁.accts pKey = some pA) (hAct : ChainPflActive df.percProgId pA) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct : byteArrayRead pA.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt : byteArrayReadPubkey pA.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hStep : OtherMarketBoundedStep df tcb allowedSigners allowedInboundPdas mktB c₁ c₂) :
    ∃ pA', c₂.accts pKey = some pA' ∧
      ((ChainPflActive df.percProgId pA' ∧ ChainLegBitIdentical c₁ c₂ pKey slotB) ∨
       ChainPflClosed df.percProgId pA') := by
  cases hStep with
  | tick _ hAccts =>
    exact ⟨pA, by rw [hAccts]; exact hOld, Or.inl ⟨hAct, fun _ _ => by unfold Chain.acctOrEmpty; rw [hAccts]⟩⟩
  | externalTx hProgOwned _ _ _ =>
    obtain ⟨lam', _, hEq'⟩ := hProgOwned pKey pA hOld hAct.1
    exact ⟨{ pA with lamports := lam' }, hEq', Or.inl ⟨⟨hAct.1, hAct.2.1, hAct.2.2⟩, fun _ _ => by unfold Chain.acctOrEmpty; rw [hEq', hOld]⟩⟩
  | targetTx metas signers ix _ hB hNoMktB =>
    unfold executeChainTxn; dsimp only
    cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
    | err _ _ => exact ⟨pA, hOld, Or.inl ⟨hAct, fun _ _ => rfl⟩⟩
    | ok v sPost =>
      cases v; exact commitTx_pfl_leg_or_closed_of_pres hB hOld hAct hSlotB
        (p1_dispatch_other_leg hB df.percProgNeSpl hOld hAct hSlotB hLegAct hLegMkt hNoMktB hDisp)
  | inboundCpi metas signers ix _ hB hNoMktB =>
    unfold executeChainTxn; dsimp only
    cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
    | err _ _ => exact ⟨pA, hOld, Or.inl ⟨hAct, fun _ _ => rfl⟩⟩
    | ok v sPost =>
      cases v; exact commitTx_pfl_leg_or_closed_of_pres hB hOld hAct hSlotB
        (p1_dispatch_other_leg hB df.percProgNeSpl hOld hAct hSlotB hLegAct hLegMkt hNoMktB hDisp)
  | matcherTx metas signers ix hCpi hPol hOp23 _ hB hNoMktB =>
    unfold executeChainTxnWithCpi; dsimp only
    cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c₁ metas signers ix df.percProgId hCpi) with
    | err _ _ => exact ⟨pA, hOld, Or.inl ⟨hAct, fun _ _ => rfl⟩⟩
    | ok v sPost =>
      cases v; exact commitTx_pfl_leg_or_closed_of_pres hB hOld hAct hSlotB
        (op23_matcher_pfl_leg_pres hB hPol hOld hAct hSlotB hLegAct hLegMkt hNoMktB
          (dispatch_op23_eq_handleTradeWithMatcher hB hOp23 hDisp))

/-- **HEADLINE P1 TRACE-LEVEL RUG ISOLATION (`p1_other_market_never_raids_leg_lockedMm`)**:
    Across ANY multi-transaction `OtherMarketBoundedTrace` (arbitrary activity on OTHER markets,
    including rugpulls, liquidations, ADL, trades, external PropAMM matchers, ticks, and external txs,
    ZERO signer assumptions!):
    if portfolio `pKey` starts active with an active leg `slotB` on `mktB`, then at `cₙ`:
    - Either `pKey` remains `ChainPflActive` with ALL 104 bytes of `leg[slotB]` (`lockedMm`, `posPnl`,
      `rawBasis`, `entryK`, `cachedMm`, `cachedIm`, `active`, `side`, `market`) 100% BIT-IDENTICAL to `c₀`,
    - Or `pKey` was closed to `ChainPflClosed` (`MAGIC_CLOSED`, permanently absorbing). -/
theorem p1_other_market_never_raids_leg_lockedMm
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {pKey mktB : Pubkey} {pA₀ : ChainAcct} {slotB : Nat} {c₀ cₙ : Chain}
    (hOld₀ : c₀.accts pKey = some pA₀) (hAct₀ : ChainPflActive df.percProgId pA₀) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct₀ : byteArrayRead pA₀.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt₀ : byteArrayReadPubkey pA₀.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hTr : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₀ cₙ) :
    ∃ pAₙ, cₙ.accts pKey = some pAₙ ∧
      ((ChainPflActive df.percProgId pAₙ ∧ ChainLegBitIdentical c₀ cₙ pKey slotB) ∨
       ChainPflClosed df.percProgId pAₙ) := by
  induction hTr with
  | refl => exact ⟨pA₀, hOld₀, Or.inl ⟨hAct₀, fun _ _ => rfl⟩⟩
  | @step c₁ c₂ _ hStep ih =>
    obtain ⟨pA₁, hOld₁, hCase₁⟩ := ih
    rcases hCase₁ with ⟨hAct₁, hLegId₁⟩ | hClosed₁
    · have hLegAct₁ : byteArrayRead pA₁.data (legByteOff slotB + LegOff.active.toNat) ≠ 0 := by
        have h := hLegId₁ LegOff.active.toNat (by decide)
        unfold Chain.acctOrEmpty at h; rw [hOld₁, hOld₀] at h; rwa [h]
      have hLegMkt₁ : byteArrayReadPubkey pA₁.data (legByteOff slotB + LegOff.market.toNat) = mktB := by
        have hBytes : ∀ k, k < 32 → byteArrayRead pA₁.data (legByteOff slotB + LegOff.market.toNat + k) = byteArrayRead pA₀.data (legByteOff slotB + LegOff.market.toNat + k) := fun k hk => by
          have h := hLegId₁ (LegOff.market.toNat + k) (by have : LegOff.market.toNat = 16 := rfl; have : PflOff.legStride.toNat = 104 := rfl; omega)
          unfold Chain.acctOrEmpty at h; rw [hOld₁, hOld₀] at h; simpa [Nat.add_assoc] using h
        have hU64 : ∀ off, (∀ k, k < 8 → byteArrayRead pA₁.data (off + k) = byteArrayRead pA₀.data (off + k)) → byteArrayReadU64 pA₁.data off = byteArrayReadU64 pA₀.data off := fun off h => by
          unfold byteArrayReadU64 byteArrayReadU32
          have e0 := h 0 (by decide); have e1 := h 1 (by decide); have e2 := h 2 (by decide); have e3 := h 3 (by decide)
          have e4 := h 4 (by decide); have e5 := h 5 (by decide); have e6 := h 6 (by decide); have e7 := h 7 (by decide)
          simp only [Nat.add_zero] at e0
          have e5' : byteArrayRead pA₁.data (off + 4 + 1) = byteArrayRead pA₀.data (off + 4 + 1) := by simpa [Nat.add_assoc] using e5
          have e6' : byteArrayRead pA₁.data (off + 4 + 2) = byteArrayRead pA₀.data (off + 4 + 2) := by simpa [Nat.add_assoc] using e6
          have e7' : byteArrayRead pA₁.data (off + 4 + 3) = byteArrayRead pA₀.data (off + 4 + 3) := by simpa [Nat.add_assoc] using e7
          rw [e0, e1, e2, e3, e4, e5', e6', e7']
        rw [← hLegMkt₀]; unfold byteArrayReadPubkey
        rw [hU64 _ (fun k hk => hBytes k (by omega)),
            hU64 _ (fun k hk => by simpa [Nat.add_assoc] using hBytes (8 + k) (by omega)),
            hU64 _ (fun k hk => by simpa [Nat.add_assoc] using hBytes (16 + k) (by omega)),
            hU64 _ (fun k hk => by simpa [Nat.add_assoc] using hBytes (24 + k) (by omega))]
      obtain ⟨pA₂, hOld₂, hCase₂⟩ := p1_step_other_market_never_raids_leg_lockedMm df tcb hOld₁ hAct₁ hSlotB hLegAct₁ hLegMkt₁ hStep
      rcases hCase₂ with ⟨hAct₂, hLegId₂⟩ | hClosed₂
      · exact ⟨pA₂, hOld₂, Or.inl ⟨hAct₂, fun off hoff => (hLegId₂ off hoff).trans (hLegId₁ off hoff)⟩⟩
      · exact ⟨pA₂, hOld₂, Or.inr hClosed₂⟩
    · -- Absorbing `ChainPflClosed` across `hStep`!
      cases hStep with
      | tick _ hAccts => exact ⟨pA₁, by rw [hAccts]; exact hOld₁, Or.inr hClosed₁⟩
      | externalTx hProgOwned _ _ _ =>
        obtain ⟨lam', _, hEq'⟩ := hProgOwned pKey pA₁ hOld₁ hClosed₁.1
        exact ⟨{ pA₁ with lamports := lam' }, hEq', Or.inr ⟨hClosed₁.1, hClosed₁.2.1, hClosed₁.2.2⟩⟩
      | targetTx metas signers ix _ hB _ =>
        unfold executeChainTxn; dsimp only
        cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
        | err _ _ => exact ⟨pA₁, hOld₁, Or.inr hClosed₁⟩
        | ok v sPost =>
          cases v; obtain ⟨pA₂, hOld₂, hCl₂⟩ := p1_closedPfl_absorbing_dispatch hB df.percProgNeSpl hOld₁ hClosed₁ hDisp
          exact ⟨pA₂, hOld₂, Or.inr hCl₂⟩
      | inboundCpi metas signers ix _ hB _ =>
        unfold executeChainTxn; dsimp only
        cases hDisp : Program.dispatch ACC_MEM_LO (serializeTx c₁ metas signers ix df.percProgId) with
        | err _ _ => exact ⟨pA₁, hOld₁, Or.inr hClosed₁⟩
        | ok v sPost =>
          cases v; obtain ⟨pA₂, hOld₂, hCl₂⟩ := p1_closedPfl_absorbing_dispatch hB df.percProgNeSpl hOld₁ hClosed₁ hDisp
          exact ⟨pA₂, hOld₂, Or.inr hCl₂⟩
      | matcherTx metas signers ix hCpi hPol hOp23 _ hB _ =>
        unfold executeChainTxnWithCpi; dsimp only
        cases hDisp : Program.dispatch ACC_MEM_LO (serializeTxWithCpi c₁ metas signers ix df.percProgId hCpi) with
        | err _ _ => exact ⟨pA₁, hOld₁, Or.inr hClosed₁⟩
        | ok v sPost =>
          cases v; obtain ⟨pA₂, hOld₂, hCl₂⟩ := p1_closedPfl_absorbing_op23 hB hPol hOp23 hOld₁ hClosed₁ hDisp
          exact ⟨pA₂, hOld₂, Or.inr hCl₂⟩

/-- **P1 Live-Portfolio Corollary (`p1_other_market_never_raids_leg_lockedMm_if_live`)**:
    Whenever `pKey` is still live (`MAGIC_PORTFOLIO`) at `cₙ` (ZERO signer assumptions!),
    ALL 104 bytes of `leg[slotB]` (`lockedMm`, `posPnl`, `rawBasis`, `entryK`, `cachedMm`,
    `cachedIm`, `active`, `side`, `market`) are 100% BIT-IDENTICAL to `c₀`! -/
theorem p1_other_market_never_raids_leg_lockedMm_if_live
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {pKey mktB : Pubkey} {pA₀ pAₙ : ChainAcct} {slotB : Nat} {c₀ cₙ : Chain}
    (hOld₀ : c₀.accts pKey = some pA₀) (hAct₀ : ChainPflActive df.percProgId pA₀) (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct₀ : byteArrayRead pA₀.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt₀ : byteArrayReadPubkey pA₀.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hTr : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₀ cₙ)
    (hLive : cₙ.accts pKey = some pAₙ ∧ byteArrayReadU32 pAₙ.data 0 = MAGIC_PORTFOLIO) :
    ChainPflActive df.percProgId pAₙ ∧ ChainLegBitIdentical c₀ cₙ pKey slotB := by
  obtain ⟨pA', hEq', hCase⟩ := p1_other_market_never_raids_leg_lockedMm df tcb hOld₀ hAct₀ hSlotB hLegAct₀ hLegMkt₀ hTr
  rw [hLive.1] at hEq'; cases hEq'
  rcases hCase with hOk | hCl
  · exact hOk
  · exact absurd (hLive.2.symm.trans hCl.2.2) (by decide)

/-- **P1 Non-Signing User Corollary (`p1_other_market_never_raids_leg_lockedMm_nonsigning`)**:
    When portfolio owner `u` never signs (`¬ allowedSigners u ∧ ∀ k, allowedInboundPdas k → k ≠ u`),
    across ANY `OtherMarketBoundedTrace` on unrelated markets, `pKey` stays permanently live AND
    ALL 104 bytes of `leg[slotB]` (`lockedMm`, `posPnl`, `rawBasis`, `entryK`, etc.) are 100% BIT-IDENTICAL! -/
theorem p1_other_market_never_raids_leg_lockedMm_nonsigning
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    {allowedSigners allowedInboundPdas : Pubkey → Prop}
    {u pKey mktB : Pubkey} {pA₀ : ChainAcct} {slotB : Nat} {c₀ cₙ : Chain}
    (hNotAllowed : ¬ allowedSigners u) (hInboundNeU : ∀ k, allowedInboundPdas k → k ≠ u)
    (hOld₀ : c₀.accts pKey = some pA₀) (hAct₀ : ChainPflActive df.percProgId pA₀)
    (hOwn₀ : byteArrayReadPubkey pA₀.data PflOff.owner.toNat = u)
    (hSlotB : slotB < MAX_LEGS.toNat)
    (hLegAct₀ : byteArrayRead pA₀.data (legByteOff slotB + LegOff.active.toNat) ≠ 0)
    (hLegMkt₀ : byteArrayReadPubkey pA₀.data (legByteOff slotB + LegOff.market.toNat) = mktB)
    (hTr : OtherMarketBoundedTrace df tcb allowedSigners allowedInboundPdas mktB c₀ cₙ) :
    ∃ pAₙ, cₙ.accts pKey = some pAₙ ∧ ChainPflActive df.percProgId pAₙ ∧
      ChainLegBitIdentical c₀ cₙ pKey slotB := by
  have hInitP : Z1BirthParams.ChainIsInitPortfolio df.percProgId u pA₀ := ⟨hAct₀.1, hAct₀.2.1, hAct₀.2.2, hOwn₀⟩
  obtain ⟨pAₙ, hEqₙ, hInitₙ, _, _, _⟩ :=
    Z1BirthParams.u2_pfl_matcherCtx_and_owner_preserved df tcb u pKey hNotAllowed (Or.inr hInboundNeU)
      hTr.toBoundedTrace hOld₀ hInitP
  exact ⟨pAₙ, hEqₙ, (p1_other_market_never_raids_leg_lockedMm_if_live df tcb hOld₀ hAct₀ hSlotB hLegAct₀ hLegMkt₀ hTr ⟨hEqₙ, hInitₙ.2.2.1⟩)⟩


end Percolator.Verify.UserPromises
