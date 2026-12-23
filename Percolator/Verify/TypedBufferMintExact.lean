import Percolator.Verify.TypedInsuranceSpecs
import Percolator.Verify.TypedShareLedgerIns

/-!
Exact pricing, receipt readback, and CPI buffer-credit theorem for compiled
kind-1 (`BufferPool`) deposits in `InsuranceModule.handleDeposit`.
The pricing equations (`buffer_price_exact`) require no CPI or layout assumptions,
and `compiled_bufferDeposit_pricing_and_cpi` composes them with receipt readback
and `CoreBufDepositCpiContract` CPI readback.
-/

namespace Percolator.Verify.TypedBufferMintExact

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner
  requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedShareLedgerIns

/-- Exact share-minting and total-supply equations for a buffer-pool deposit. -/
structure BufferPriceFacts (total buffer amount minShares minted newTotal : UInt64) : Prop where
  mintedNat : minted.toNat = insDepositMintNat total.toNat buffer.toNat amount.toNat
  mintedPos : 0 < minted.toNat
  minFloor : minShares.toNat ≤ minted.toNat
  totalZero : total = 0 →
    1000 < amount.toNat ∧ minted.toNat = amount.toNat - 1000 ∧ newTotal.toNat = buffer.toNat + amount.toNat
  totalPos : total ≠ 0 →
    0 < buffer.toNat ∧ minted.toNat = amount.toNat * total.toNat / buffer.toNat ∧
    newTotal.toNat = total.toNat + minted.toNat

/-- Bootstrap branch (`total == 0`): `minted = amount - 1000`, `newTotal = buffer + amount`. -/
theorem buffer_price_bootstrap {buffer amount minted newTotal : UInt64} {s priced : SvmState}
    (hRun : (do
      SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
      let tot ← checkedAdd64 buffer amount
      pure (amount - DEAD_INS_SHARES, tot)) s = .ok (minted, newTotal) priced) :
    1000 < amount.toNat ∧ minted.toNat = amount.toNat - 1000 ∧
    newTotal.toNat = buffer.toNat + amount.toNat ∧ 0 < minted.toNat ∧
    minted.toNat = insDepositMintNat 0 buffer.toNat amount.toNat ∧ priced = s := by
  obtain ⟨_, s1, hreq, hrest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨hcond, rfl⟩ := (require_ok_iff ..).mp hreq
  obtain ⟨tot, s2, hadd, hpure⟩ := (bind_ok_iff ..).mp hrest
  obtain ⟨hlt, rfl, _, rfl⟩ := (checkedAdd64_ok_iff ..).mp hadd
  obtain ⟨hpair, rfl⟩ := (pure_ok_iff ..).mp hpure
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  have hdead : DEAD_INS_SHARES.toNat = 1000 := rfl
  have hlt1000 : 1000 < amount.toNat := by
    simpa only [hdead] using UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hcond)
  have hsub : (amount - DEAD_INS_SHARES).toNat = amount.toNat - 1000 := by
    rw [u64_sub_toNat_noWrap (Nat.le_of_lt (hdead.symm ▸ hlt1000)), hdead]
  exact ⟨hlt1000, hsub, u64_add_toNat_noWrap hlt, by omega, by
    simpa only [insDepositMintNat, ↓reduceIte, hdead] using hsub, rfl⟩

/-- Existing-supply branch (`total ≠ 0`): `buffer > 0`, `minted = amount * total / buffer`,
    `newTotal = total + minted`. -/
theorem buffer_price_existing {total buffer amount minted newTotal : UInt64} {s priced : SvmState}
    (ht : total ≠ 0) (room8 : StackRoom s 8)
    (hRun : (do
      SolanaM.require (decide (buffer > 0)) IErr.poolWipedOut
      let m ← Math.mulDiv64 amount total buffer
      SolanaM.require (decide (m > 0)) PErr.invalidParams
      let tot ← checkedAdd64 total m
      pure (m, tot)) s = .ok (minted, newTotal) priced) :
    0 < buffer.toNat ∧ minted.toNat = amount.toNat * total.toNat / buffer.toNat ∧
    0 < minted.toNat ∧ newTotal.toNat = total.toNat + minted.toNat ∧
    minted.toNat = insDepositMintNat total.toNat buffer.toNat amount.toNat ∧
    StackStep s priced 8 ∧ CfgEq s priced ∧ SymExec.SymFrame (fun _ => False) s priced := by
  obtain ⟨_, s1, hbuf, hrest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, hs1⟩ := (require_ok_iff ..).mp hbuf
  subst s1
  obtain ⟨m, s2, hmd, hrest2⟩ := (bind_ok_iff ..).mp hrest
  obtain ⟨_, s3, hmPos, hrest3⟩ := (bind_ok_iff ..).mp hrest2
  obtain ⟨hmCond, hs3⟩ := (require_ok_iff ..).mp hmPos
  subst s3
  obtain ⟨tot, s4, hadd, hpure⟩ := (bind_ok_iff ..).mp hrest3
  obtain ⟨hlt, rfl, _, hs4⟩ := (checkedAdd64_ok_iff ..).mp hadd
  subst s4
  obtain ⟨hpair, hs5⟩ := (pure_ok_iff ..).mp hpure
  subst hs5
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨hbPos, hq, _, _, hStep, _, _⟩ := mulDiv64_full_spec amount total buffer minted s priced room8 hmd
  have hmGt : 0 < minted.toNat := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hmCond)
  have htNe : total.toNat ≠ 0 := fun h0 => ht (UInt64.toNat_inj.mp h0)
  have hForm : insDepositMintNat total.toNat buffer.toNat amount.toNat =
      amount.toNat * total.toNat / buffer.toNat := by
    simp only [insDepositMintNat, htNe, Nat.ne_of_gt hbPos, ↓reduceIte]
  have hCfg : CfgEq s priced :=
    ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmd).2.2.2.2.2.2.2, LinkPres.mulDiv _ _ _ _ _ _ hmd⟩
  exact ⟨hbPos, hq, hmGt, u64_add_toNat_noWrap hlt, hq.trans hForm.symm, hStep, hCfg,
    SymExec.SymFrame.of_mulDiv64 room8.1 hmd⟩

private theorem buffer_price_dispatch {total buffer amount minSh minted newTot : UInt64}
    {s s2 : SvmState} (room8 : StackRoom s 8) (hFloor : minSh.toNat ≤ minted.toNat)
    (hPr : (if total == 0 then do
        SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
        let tot ← checkedAdd64 buffer amount
        pure (amount - DEAD_INS_SHARES, tot)
      else do
        SolanaM.require (decide (buffer > 0)) IErr.poolWipedOut
        let m ← Math.mulDiv64 amount total buffer
        SolanaM.require (decide (m > 0)) PErr.invalidParams
        let tot ← checkedAdd64 total m
        pure (m, tot)) s = .ok (minted, newTot) s2) :
    BufferPriceFacts total buffer amount minSh minted newTot ∧
    StackStep s s2 8 ∧ CfgEq s s2 ∧ SymExec.SymFrame (fun _ => False) s s2 := by
  by_cases h0 : total = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte] at hPr
    obtain ⟨h1000, hm, hnt, hpos, hnat, hs2⟩ := buffer_price_bootstrap hPr
    subst s2
    rw [h0]
    exact ⟨⟨hnat, hpos, hFloor, fun _ => ⟨h1000, hm, hnt⟩, fun hne => absurd rfl hne⟩,
      StackStep.refl _ _, ⟨rfl, rfl⟩, SymExec.SymFrame.refl _ _⟩
  · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at hPr
    obtain ⟨hb, hm, hpos, hnt, hnat, hst, hcg, hfr⟩ := buffer_price_existing h0 room8 hPr
    exact ⟨⟨hnat, hpos, hFloor, fun heq => absurd heq h0, fun _ => ⟨hb, hm, hnt⟩⟩, hst, hcg, hfr⟩

/-- Exact kind-1 buffer deposit pricing extracted from `ins_deposit_split`, with no
    layout or CPI-contract assumptions. -/
theorem buffer_price_exact {input : Ptr} {s s' : SvmState}
    (room8 : StackRoom s 8) (kind : peekPoolKind input s = .ok 1 s)
    (run : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      ∃ minted newTotal : UInt64,
        BufferPriceFacts (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares))
          (s.readU64 (a.market.dataPtr + MktOff.buffer)) (s.readU64 (a.ix.ptr + 1))
          (if a.ix.len ≥ 17 then s.readU64 (a.ix.ptr + 9) else 0) minted newTotal := by
  obtain ⟨a, hadm, k, minSh, nav, navSt, minted, newTot, priced, _, _, _, _,
    hpeek, hmin, _, hnav, _, _, hprice, hge, _, _, _, _⟩ := ins_deposit_split run
  rw [kind] at hpeek
  cases hpeek
  have hnav1 : depositNav 1 a.market.dataPtr s =
      .ok (s.readU64 (a.market.dataPtr + MktOff.buffer)) s := by
    unfold depositNav
    simpa only [show ((1 : UInt8) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] using
      (loadU64_ok_iff ..).mpr ⟨rfl, rfl⟩
  rw [hnav1] at hnav
  cases hnav
  exact ⟨a, hadm.parsed, minted, newTot, hmin ▸
    (buffer_price_dispatch room8 (UInt64.le_iff_toNat_le.mp hge) hprice).1⟩

/-- Fresh-or-existing receipt initialization followed by the share credit: fresh
    receipts start from `0`, existing receipts retain prior shares, and both end
    at `prior + minted` without overflow. -/
theorem buffer_receipt_readback {s priced init : SvmState} {pool receipt owner : AccountView}
    {minted : UInt64} (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hFr : SymExec.SymFrame (fun _ => False) s priced) (hRec : inAccMem receipt.dataPtr 136)
    (hInit : (if priced.readU32 (receipt.dataPtr + InsRecOff.magic) == 0 then do
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords receipt.dataPtr 0 (InsRecOff.size >>> 3)
        storeU32 receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (receipt.dataPtr + InsRecOff.pool) pool.keyPtr
        pubkeyCopy (receipt.dataPtr + InsRecOff.owner) owner.keyPtr
      else do
        SolanaM.require (priced.readU32 (receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT)
          PErr.invalidMagic
        SolanaM.require (← pubkeyEq (receipt.dataPtr + InsRecOff.pool) pool.keyPtr) IErr.poolMismatch
        SolanaM.require (← pubkeyEq (receipt.dataPtr + InsRecOff.owner) owner.keyPtr) PErr.ownerMismatch)
      priced = .ok () init)
    {newSh : UInt64} {u : SvmState}
    (hAdd : checkedAdd64 (init.readU64 (receipt.dataPtr + InsRecOff.shares)) minted init =
      .ok newSh u) :
    let prior := if s.readU32 (receipt.dataPtr + InsRecOff.magic) = 0 then 0
      else s.readU64 (receipt.dataPtr + InsRecOff.shares)
    StackStep priced init 0 ∧ CfgEq priced init ∧
    SymExec.SymFrame (inSpan receipt.dataPtr InsRecOff.size) priced init ∧
    init.readU64 (receipt.dataPtr + InsRecOff.shares) = prior ∧
    newSh = prior + minted ∧ newSh.toNat = prior.toNat + minted.toNat := by
  have v : SpanValid receipt.dataPtr InsRecOff.size := hRec
  have hMagEq : priced.readU32 (receipt.dataPtr + InsRecOff.magic) =
      s.readU32 (receipt.dataPtr + InsRecOff.magic) := by svm_frame_close
  have hShEq : priced.readU64 (receipt.dataPtr + InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsRecOff.shares) := by svm_frame_close
  obtain ⟨hlt, rfl, _, _⟩ := (checkedAdd64_ok_iff ..).mp hAdd
  by_cases hc : s.readU32 (receipt.dataPtr + InsRecOff.magic) = 0
  · simp only [hMagEq, hc, beq_self_eq_true, ↓reduceIte] at hInit
    svm_symexec hInit
    have hz : CfgEq priced init := ⟨(pubkeyCopy_meta hcopy_1).1.trans ((pubkeyCopy_meta hcopy).1.trans
      ((congrArg SvmState.cpiHandler hpriced₂).trans
        ((zeroWords_metaPres _ _ _).cpiHandler (s' := priced₁) hzero))),
      (pubkeyCopy_link hcopy_1).trans ((pubkeyCopy_link hcopy).trans
        ((congrArg SvmState.linkedCalleeProgs hpriced₂).trans
          (LinkPres.zeroWords _ _ _ priced () priced₁ hzero)))⟩
    have hzs := (zeroWords_spec _ _ priced priced₁ v.2 hzero).2.2.2.2.2.2.2.2.1
    have hSh0 : init.readU64 (receipt.dataPtr + InsRecOff.shares) = 0 :=
      (show init.readU64 _ = priced₁.readU64 _ by svm_frame_close).trans
        (hzs InsRecOff.shares (by decide))
    simp only [hc, ↓reduceIte]
    exact ⟨hstack, hz, by svm_frame_close, hSh0, by rw [hSh0], by
      rw [hSh0] at hlt ⊢
      exact u64_add_toNat_noWrap hlt⟩
  · have hbf : (priced.readU32 (receipt.dataPtr + InsRecOff.magic) == 0) = false :=
      beq_false_of_ne (hMagEq ▸ hc)
    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hInit
    svm_symexec hInit
    subst hpost
    simp only [hc, ↓reduceIte]
    exact ⟨StackStep.refl _ _, ⟨rfl, rfl⟩, SymExec.SymFrame.refl _ _, hShEq, by rw [hShEq], by
      rw [hShEq] at hlt ⊢
      exact u64_add_toNat_noWrap hlt⟩

private theorem branch_bind {α β : Type} {c : Prop} [Decidable c] {x y : SolanaM α}
    {f : α → SolanaM β} {r : β} {v w : SvmState}
    (h : (if c then x >>= f else y >>= f) v = .ok r w) :
    ∃ z u, (if c then x else y) v = .ok z u ∧ f z u = .ok r w := by
  by_cases hc : c
  · simp only [hc, ite_true] at h ⊢
    exact (bind_ok_iff ..).mp h
  · simp only [hc, ite_false] at h ⊢
    exact (bind_ok_iff ..).mp h

/-- Full kind-1 (`BufferPool`) deposit theorem: unconditional exact pricing,
    plus receipt share readback, pool total-share readback, and Core CPI buffer credit. -/
theorem compiled_bufferDeposit_pricing_and_cpi {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      ∃ minted newTotal : UInt64,
        BufferPriceFacts (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares))
          (s.readU64 (a.market.dataPtr + MktOff.buffer)) (s.readU64 (a.ix.ptr + 1))
          (if a.ix.len ≥ 17 then s.readU64 (a.ix.ptr + 9) else 0) minted newTotal ∧
        (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
            a.tokenProgram a.core → s.linkedCalleeProgs = [] →
          CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
          let prior := if s.readU32 (a.receipt.dataPtr + InsRecOff.magic) = 0 then 0
            else s.readU64 (a.receipt.dataPtr + InsRecOff.shares)
          (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
            (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
          s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = newTotal ∧
          s'.readU64 (a.receipt.dataPtr + InsRecOff.shares) = prior + minted ∧
          (s'.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat = prior.toNat + minted.toNat) := by
  have room8 : StackRoom s 8 := ⟨by omega, hi⟩
  obtain ⟨k', u', hk', hK⟩ := (bind_ok_iff ..).mp run
  rw [kind] at hk'
  cases hk'
  unfold InsuranceModule.handleDepositK at hK
  svm_symexec hK using [InsuranceModule.requireNonDup, checkInsPool]
  replace hK := peel_optLoad hK
  svm_symexec hK using [depositNav, requireMarketId]
  generalize mintTail : (fun x : UInt64 × UInt64 =>
    (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at hK
  obtain ⟨⟨minted, newTotSh⟩, s2, hPr, hK⟩ := branch_bind (by simpa only [← bind_assoc] using hK)
  rw [← mintTail] at hK
  dsimp only at hK
  svm_symexec hK
  obtain ⟨hPrice, hst2, hcp2, hFr2⟩ := buffer_price_dispatch room8 (UInt64.le_iff_toNat_le.mp hreq_24)
    (by simpa only [bind_assoc] using hPr)
  have hIx9 : 9 ≤ ix.len.toNat := hreq.2.elim (fun h9 => h9 ▸ by decide)
    (fun h17 => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h17))
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, hIx9, hcursor, hcursor_1, hcursor_2, hcursor_3,
      hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩, minted, newTotSh, hPrice, ?_⟩
  intro hL hLink hCore
  obtain ⟨vP, vR, marketSpan⟩ := hL.spans
  have d := hL.poolRecDisj
  generalize recTail : (loadU64 (AccountView.dataPtr receipt) InsRecOff.shares >>= _) = afterRec at hK
  obtain ⟨⟨⟩, sm, hInit, hK⟩ := branch_bind (by simpa only [← bind_assoc] using hK)
  rw [← recTail] at hK
  obtain ⟨oldSh, sA, hLd1, hK⟩ := (bind_ok_iff ..).mp hK
  obtain ⟨rfl, hsA⟩ := (loadU64_ok_iff ..).mp hLd1
  obtain ⟨oldMin, sB, hLd2, hK⟩ := (bind_ok_iff ..).mp (hsA ▸ hK)
  obtain ⟨rfl, hsB⟩ := (loadU64_ok_iff ..).mp hLd2
  obtain ⟨newSh, sC, hAdd, hK⟩ := (bind_ok_iff ..).mp (hsB ▸ hK)
  obtain ⟨hsm, hcpm, hF3, _, hNewEq, hNewNat⟩ :=
    buffer_receipt_readback hi hFr2 vR (by simpa only [bind_assoc] using hInit) hAdd
  have hsCEq : sC = sm := ((checkedAdd64_ok_iff ..).mp hAdd).2.2.2
  subst sC
  have hSpm : StackRoom sm 657 := (hst2.trans hsm).room_after ⟨by omega, hi⟩
  svm_symexec hK using [ins_clock, peel_accs7_alloc]
  have hS0 : sm₈.readU64 (pool.dataPtr + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
  have hR0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = newSh := by svm_frame_close
  obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp hK
  obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
  have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
    unfold moduleWrites
    svm_frame_close
  obtain ⟨hL', e1, headers, market⟩ := LiquidityLayout.transport hL hMS8
    (fun _ h => h) (fun _ h => Or.inr h) (by simp) (by simp)
  have mh := headers mkt (by simp)
  obtain ⟨lo7, hi7⟩ := hstack.room_after (need := 617) hSpm
  have ecp : CfgEq s sm₇ := by
    simp only [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂, CfgEq, writeU64_cpi, writeU32_cpi, writeU64_link, writeU32_link]
    exact ⟨hgetClockSlot.1.trans (hcpm.1.trans hcp2.1), hgetClockSlot.2.trans (hcpm.2.trans hcp2.2)⟩
  obtain ⟨hNW2, hI, _, _, hP, hRecPres⟩ := cpiDepositBuffer_ok (by omega) (by omega)
    (hstackAlloc_1.2.trans (ecp.2.trans hLink)) hstackAlloc_3
    (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17) hL'
    (e1 ▸ hstackAlloc_1.1 ▸ ecp.1 ▸ hCore) hCpi
  have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
  rw [← market.readU64 (off := MktOff.buffer) marketSpan (by decide)] at hNW2 hI
  have hRecFin := ((logEq _).1).trans ((hRecPres InsRecOff.shares (by decide)).trans hR0)
  exact ⟨(congrArg UInt64.toNat (((logEq _).1).trans hI)).trans (u64_add_toNat_noWrap hNW2),
    ((logEq _).1).trans (hP.trans hS0), hRecFin.trans hNewEq, (congrArg UInt64.toNat hRecFin).trans hNewNat⟩

end Percolator.Verify.TypedBufferMintExact

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedBufferMintExact."
#print axioms Percolator.Verify.TypedBufferMintExact.buffer_price_exact
#print axioms Percolator.Verify.TypedBufferMintExact.compiled_bufferDeposit_pricing_and_cpi
