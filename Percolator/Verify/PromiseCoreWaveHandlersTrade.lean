/-
  Percolator.Verify.PromiseCoreWaveHandlersTrade — 3-account (`dex`, `market`, `portfolio`) handlers
  of `WaveHandlers.trade`: opcodes 10 (`RefreshLeg`), 13 (`ClearDeadLeg`), and 17 (`ClaimResolved`).
  Defines `DM`, `DmpPost`, `DmpEntry`, `Keep`. Proves `commit_quad_tail`, `dmpStep`, `dmpEntry`,
  `DmpEntry.finish`, `settle_dm`, `refreshLeg_both`, `sweep_keeps`, `claimResolved_both`,
  `closeLong_rel`, `closeShort_rel`, `close_rel`, `clearDeadLeg_both`.
-/
import Percolator.Verify.PromiseCoreWaveHandlers
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.PromiseCoreKernelFootprints
import Percolator.Verify.TypedRefreshDslBridge
import Percolator.Verify.ClaimResolvedDslSpec
import Percolator.Verify.ClearDeadLegFwdSpec
namespace Percolator.Verify

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.AgaveAuto Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit slotDirty)
variable {ok : DexOp → Prop} {bad buf : Bool}
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {φ : Type} {F : Market → φ}

namespace PromiseCoreWaveHandlersTrade

/-- A leg's contribution to `legSum f`: `f l` when active. -/
def legVal (f : Leg → UInt64) (l : Leg) : Nat := if l.active = 0 then 0 else (f l).toNat
/-- Sum of `legVal f` over a leg table. -/
def fieldSum (f : Leg → UInt64) (L : Nat → Leg) : Nat :=
  ((List.range MAX_LEGS.toNat).map fun j => legVal f (L j)).sum
/-- A leg's contribution to `PflMmExact`: its `lockedMm` when active. -/
abbrev legLock (l : Leg) : Nat := legVal Leg.lockedMm l
/-- Sum of `legLock` over a leg table, the right-hand side of `PflMmExact`. -/
abbrev lockSum (L : Nat → Leg) : Nat := fieldSum Leg.lockedMm L
/-- All three header margin aggregates equal their active-leg sums and every inactive/flat leg has zero margins. -/
def PflExact (H : PortfolioHeader) (L : Nat → Leg) : Prop :=
  H.totalLockedMm.toNat = fieldSum Leg.lockedMm L ∧
  H.totalMm.toNat = fieldSum Leg.cachedMm L ∧
  H.totalIm.toNat = fieldSum Leg.cachedIm L ∧
  ∀ j, j < 8 → LegFlatZero (L j)
/-- One-leg margin balance between `(H, L)` and `(H', L')` for all three aggregates plus `LegFlatZero`. -/
def LegMove (H H' : PortfolioHeader) (L L' : Leg) : Prop :=
  (legVal Leg.lockedMm L ≤ H.totalLockedMm.toNat →
    H'.totalLockedMm.toNat + legVal Leg.lockedMm L = H.totalLockedMm.toNat + legVal Leg.lockedMm L') ∧
  (legVal Leg.cachedMm L ≤ H.totalMm.toNat →
    H'.totalMm.toNat + legVal Leg.cachedMm L = H.totalMm.toNat + legVal Leg.cachedMm L') ∧
  (legVal Leg.cachedIm L ≤ H.totalIm.toNat →
    H'.totalIm.toNat + legVal Leg.cachedIm L = H.totalIm.toNat + legVal Leg.cachedIm L') ∧
  (LegFlatZero L → LegFlatZero L')

/-- `fieldSum f` follows a header total when one leg and the header total move by the same amount. -/
theorem fieldSum_move (f : Leg → UInt64) {tot tot' : UInt64} {L L' : Nat → Leg} {i : Nat} (hi : i < 8)
    (others : ∀ j, j < 8 → j ≠ i → legVal f (L' j) = legVal f (L j))
    (move : legVal f (L i) ≤ tot.toNat → tot'.toNat + legVal f (L i) = tot.toNat + legVal f (L' i))
    (h : tot.toNat = fieldSum f L) : tot'.toNat = fieldSum f L' := by
  have upd := sum_update (fun j => legVal f (L j)) (fun j => legVal f (L' j)) i 8 hi others
  have le := le_sum (fun j => legVal f (L j)) i hi
  unfold fieldSum at h ⊢
  rw [show MAX_LEGS.toNat = 8 from rfl] at h ⊢
  omega

/-- `lockSum` follows the header when one leg and the header's aggregate lock move by the same amount. -/
theorem lockSum_move {H H' : PortfolioHeader} {L L' : Nat → Leg} {i : Nat} (hi : i < 8)
    (others : ∀ j, j < 8 → j ≠ i → legLock (L' j) = legLock (L j))
    (move : legLock (L i) ≤ H.totalLockedMm.toNat →
      H'.totalLockedMm.toNat + legLock (L i) = H.totalLockedMm.toNat + legLock (L' i))
    (h : H.totalLockedMm.toNat = lockSum L) : H'.totalLockedMm.toNat = lockSum L' :=
  fieldSum_move Leg.lockedMm hi others move h

theorem fieldSum_congr (f : Leg → UInt64) {L L' : Nat → Leg} (h : ∀ j, j < 8 → legVal f (L' j) = legVal f (L j)) :
    fieldSum f L' = fieldSum f L :=
  congrArg List.sum (List.map_congr_left fun j hj => h j (List.mem_range.mp hj))

theorem lockSum_congr {L L' : Nat → Leg} (h : ∀ j, j < 8 → legLock (L' j) = legLock (L j)) : lockSum L' = lockSum L :=
  fieldSum_congr Leg.lockedMm h

theorem pflExact_move {H H' : PortfolioHeader} {L L' : Nat → Leg} {i : Nat} (hi : i < 8)
    (others : ∀ j, j < 8 → j ≠ i → L' j = L j) (move : LegMove H H' (L i) (L' i))
    (h : PflExact H L) : PflExact H' L' :=
  ⟨fieldSum_move Leg.lockedMm hi (fun j hj hne => congrArg _ (others j hj hne)) move.1 h.1,
   fieldSum_move Leg.cachedMm hi (fun j hj hne => congrArg _ (others j hj hne)) move.2.1 h.2.1,
   fieldSum_move Leg.cachedIm hi (fun j hj hne => congrArg _ (others j hj hne)) move.2.2.1 h.2.2.1,
   fun j hj => by
     by_cases e : j = i
     · exact e ▸ move.2.2.2 (h.2.2.2 i hi)
     · exact (others j hj e) ▸ h.2.2.2 j hj⟩

theorem pflExact_congr {H : PortfolioHeader} {L L' : Nat → Leg} (h : ∀ j, j < 8 → L' j = L j)
    (p : PflExact H L) : PflExact H L' :=
  ⟨p.1.trans (fieldSum_congr Leg.lockedMm fun j hj => congrArg _ (h j hj)).symm,
   p.2.1.trans (fieldSum_congr Leg.cachedMm fun j hj => congrArg _ (h j hj)).symm,
   p.2.2.1.trans (fieldSum_congr Leg.cachedIm fun j hj => congrArg _ (h j hj)).symm,
   fun j hj => (h j hj) ▸ p.2.2.2 j hj⟩

theorem legMove_of_fields {H H' : PortfolioHeader} {L L' : Leg}
    (hH : (H'.totalLockedMm, H'.totalMm, H'.totalIm) = (H.totalLockedMm, H.totalMm, H.totalIm))
    (hL : (L'.active, L'.side, L'.lockedMm, L'.cachedMm, L'.cachedIm) =
      (L.active, L.side, L.lockedMm, L.cachedMm, L.cachedIm)) : LegMove H H' L L' := by
  obtain ⟨hl, hm, hi⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hH
  obtain ⟨la, ls, ll, lm, li⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hL
  refine ⟨fun _ => by simp only [legVal, hl, la, ll], fun _ => by simp only [legVal, hm, la, lm],
    fun _ => by simp only [legVal, hi, la, li], fun hf h => ?_⟩
  rw [la, ls] at h
  obtain ⟨z1, z2, z3⟩ := hf h
  exact ⟨lm.trans z1, li.trans z2, ll.trans z3⟩

/-- Lift a `syncLegMargins_spec` result on an active leg directly to `LegMove`. -/
theorem legMove_of_sync {H H' : PortfolioHeader} {L L' : Leg} {M : Market} {newMm newIm oldLock cap tlm : UInt64}
    (act : L.active ≠ 0) (hNm : newMm.toNat = newMarginNat L' M M.mmBps)
    (hNi : newIm.toNat = newMarginNat L' M M.imBps)
    (hLt : H'.totalLockedMm.toNat + L.lockedMm.toNat = H.totalLockedMm.toNat + L'.lockedMm.toNat)
    (hMt : L.cachedMm.toNat ≤ H.totalMm.toNat →
      H'.totalMm.toNat + L.cachedMm.toNat = H.totalMm.toNat + L'.cachedMm.toNat)
    (hIt : L.cachedIm.toNat ≤ H.totalIm.toNat →
      H'.totalIm.toNat + L.cachedIm.toNat = H.totalIm.toNat + L'.cachedIm.toNat)
    (hAct : L'.active = L.active := by rfl) (hCm : L'.cachedMm = newMm := by rfl)
    (hCi : L'.cachedIm = newIm := by rfl)
    (hLk : L'.lockedMm = (lockRebal oldLock newMm cap tlm).1 := by rfl) : LegMove H H' L L' :=
  ⟨by simpa only [legVal, act, hAct, ↓reduceIte] using fun _ => hLt,
   by simpa only [legVal, act, hAct, ↓reduceIte] using hMt,
   by simpa only [legVal, act, hAct, ↓reduceIte] using hIt,
   fun _ hOr => by
     obtain ⟨z1, z2, z3⟩ := syncFlatZero (hOr.resolve_left (hAct ▸ act)) hNm hNi
     exact ⟨hCm.trans z1, hCi.trans z2, hLk.trans z3⟩⟩

/-- `freeLegIfEmpty` writes only its leg, keeps dex, market and header, and preserves `PflExact`. -/
theorem free_tail {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s t : SvmState}
    (h : freeLegIfEmpty p i s = .ok () t) : MemStackOr s t (inSpan (legPtrAt p i) Leg.size) ∧
    Dex.read t d = Dex.read s d ∧ Market.read t m = Market.read s m ∧
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (PflExact (PortfolioHeader.read s p) (fun j => Leg.read s (legPtrAt p (.ofNat j))) →
      PflExact (PortfolioHeader.read t p) (fun j => Leg.read t (legPtrAt p (.ofNat j)))) := by
  obtain ⟨fw, zero, keep, fo, fh, fd, fm⟩ := freeLegIfEmpty_spec pf i hi s t h
  refine ⟨MemStackOr.weaken (fun _ hx => inFieldSpans_inSpan (pf.leg hi).vl (by decide) hx) fw, fd, fm, fh,
    fun hEx => ?_⟩
  rw [fh]
  by_cases cnd : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
  · have z := zero cnd
    have ⟨hm0, hi0, hl0⟩ := hEx.2.2.2 i.toNat hi (.inr (by simpa only [UInt64.ofNat_toNat] using cnd.2.1))
    have hLeg : LegMove (PortfolioHeader.read s p) (PortfolioHeader.read s p)
        (Leg.read s (legPtrAt p (.ofNat i.toNat))) (Leg.read t (legPtrAt p (.ofNat i.toNat))) := by
      dsimp only at hm0 hi0 hl0
      rw [UInt64.ofNat_toNat] at hm0 hi0 hl0 ⊢
      refine ⟨fun _ => by simp only [z, legVal, hl0, zeroLeg, ite_self, UInt64.toNat_zero],
        fun _ => by simp only [z, legVal, hm0, zeroLeg, ite_self, UInt64.toNat_zero],
        fun _ => by simp only [z, legVal, hi0, zeroLeg, ite_self, UInt64.toNat_zero],
        fun _ _ => z ▸ ⟨rfl, rfl, rfl⟩⟩
    exact pflExact_move hi (fun j hj hne => fo _ (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne)) hLeg hEx
  · rw [keep cnd]
    exact hEx

/-- Dex and market clauses of a handler step. Reflexive and transitive, so kernel steps compose. The market keeps
    its oracle fields, and `cumBadDebtPaid` / `buffer` when the flag `bad` / `buf` is set (`keptOf`), while carrying
    `BufRel` and `DexTrace ok` on the DEX buckets. -/
structure DM (ok : DexOp → Prop) (bad buf : Bool) (D D' : Dex) (M M' : Market) : Prop where
  dex : (D'.magic, D'.quoteMint, D'.vaultPda, D'.vaultBalance) = (D.magic, D.quoteMint, D.vaultPda, D.vaultBalance)
  buckets : DexBucketsConserved D → DexBucketsConserved D'
  mktInv : MktGlobalInv M → MktGlobalInv M'
  mkt : (M'.magic, M'.dex, mktFrozenFields M', keptOf true bad buf M') =
    (M.magic, M.dex, mktFrozenFields M, keptOf true bad buf M)
  ins : InsRel M M'
  bufRel : M.status ≠ STATUS_RESOLVED → BufRel M M'
  dexStep : DexTrace ok D D'
theorem DM.refl {D : Dex} {M : Market} : DM ok bad buf D D M M := ⟨rfl, id, id, rfl, .refl, fun _ => .refl, .refl _⟩
theorem DM.mono {P Q : DexOp → Prop} (h : ∀ k, P k → Q k) {D D' : Dex} {M M' : Market}
    (x : DM P bad buf D D' M M') : DM Q bad buf D D' M M' :=
  ⟨x.dex, x.buckets, x.mktInv, x.mkt, x.ins, x.bufRel, x.dexStep.mono h⟩
theorem DM.trans {D D1 D2 : Dex} {M M1 M2 : Market} (a : DM ok bad buf D D1 M M1)
    (b : DM ok bad buf D1 D2 M1 M2) : DM ok bad buf D D2 M M2 :=
  ⟨b.dex.trans a.dex, b.buckets ∘ a.buckets, b.mktInv ∘ a.mktInv, b.mkt.trans a.mkt,
    a.ins.trans b.ins,
    fun h => (a.bufRel h).transLive (b.bufRel (mt a.ins.st.mp h)) (mt b.ins.st.mp (mt a.ins.st.mp h)),
    a.dexStep.trans b.dexStep⟩
/-- A settlement relation with conserved buckets and vault balance is a `DM` step. -/
theorem DM.ofRel {D D' : Dex} {M M' : Market} {st : Prop} (rel : MktRel D D' M M' st)
    (hb : bucketSum D' = bucketSum D) (hV : D'.vaultBalance = D.vaultBalance)
    (hs : (bad || buf) = true → st)
    (hDex : ∀ k, k = .pnl ∨ k = .loser ∨ (k = .badDebt ∧ ¬ st) → ok k) : DM ok bad buf D D' M M' := by
  obtain ⟨k1, k2, k3, k4, k5, -, -, -, k9, k10, k11, k12, k13⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [settlementKeys, Prod.mk.injEq] using rel.keys
  obtain ⟨sf, zero, kBuf, kBad⟩ := rel.badDebt
  have kept : keptOf true bad buf M' = keptOf true bad buf M := by
    unfold keptOf oracleF
    rw [k10, k11, k12, k13]
    by_cases on : (bad || buf) = true
    · rw [kBuf, kBad, zero (hs on), minU_zero_left, UInt64.add_zero, UInt64.sub_zero]
    · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at on
      rw [on.1, on.2]
      rfl
  exact ⟨by rw [k1, k2, k3, hV], fun h => hb.trans (h.trans (congrArg UInt64.toNat hV).symm), rel.inv,
    by rw [k4, k5, k9, kept], rel.ins, fun hNs => rel.bufRel (mt rel.ins.st.mp hNs), rel.dex.mono hDex⟩
/-- What a `(dex, market, portfolio)` handler has to establish about its typed post-state. -/
structure DmpPost (ok : DexOp → Prop) (bad buf : Bool) (D D' : Dex) (M M' : Market) (H H' : PortfolioHeader)
    (L L' : Nat → Leg) : Prop extends DM ok bad buf D D' M M' where
  pfl : (H'.magic, H'.dex) = (H.magic, H.dex)
  locks : PflExact H L → PflExact H' L'

/-- **Shared commit tail.** `stepFacts_core` with its vault-ledger clause discharged, plus `MktsRel R`, `BufRel`,
    and `DexBucketsRel ok`. -/
theorem commit_quad_tail {R : Market → Market → Prop} (hR : ∀ M, R M M) (hInv : w.Inv c) {dirty : Pubkey → Prop}
    (af : CreditFrame c (commitTx c metas signers sPost) dirty)
    (clear : DirectOp o → ∀ k, dirty k → ∀ a, (commitTx c metas signers sPost).accts k = some a → ¬ NativeAccount a)
    {kD : Pubkey} {d d' : ChainAcct} {M M' : Market}
    (hd : c.accts kD = some d) (hd' : (commitTx c metas signers sPost).accts kD = some d')
    (isD' : IsDexAcct w.progId d') (dm : DM ok bad buf (dexOf d) (dexOf d') M M')
    (nV : ∀ vA, c.accts w.vaultKey = some vA → vA.isInitSplTokenV1 → ¬ dirty w.vaultKey)
    (nD : ∀ dA, c.accts w.dexKey = some dA → IsDexAcct w.progId dA → kD ≠ w.dexKey → ¬ dirty w.dexKey)
    (hDirty : ∀ k, dirty k → DirtyOK w F (o == .closeAccount) c (commitTx c metas signers sPost) k)
    (hIns : ∀ k, dirty k → ∀ a a', c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a → R (mktOf a) (mktOf a'))
    (hBuf : ∀ k, dirty k → ∀ a a', c.accts k = some a → (commitTx c metas signers sPost).accts k = some a' →
      IsMktAcct w.progId a → BufRel (mktOf a) (mktOf a')) :
    StepBoth (DexBucketsRel ok) R w F o c (commitTx c metas signers sPost) := by
  have keep {k : Pubkey} {a : ChainAcct} (nk : ¬ dirty k) (ha : c.accts k = some a) :
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data :=
    (af.present k a nk ha).imp fun a' h => ⟨h.1, h.2.1, h.2.2.1⟩
  have readDex {a : ChainAcct} (ha : c.accts w.dexKey = some a) (valid : IsDexAcct w.progId a) :
      ∃ a', (commitTx c metas signers sPost).accts w.dexKey = some a' ∧ IsDexAcct w.progId a' ∧
        DM ok bad buf (dexOf a) (dexOf a') M (if kD = w.dexKey then M' else M) := by
    split
    · rename_i eq
      cases Option.some.inj ((eq ▸ hd).symm.trans ha)
      exact ⟨d', eq ▸ hd', isD', dm⟩
    · obtain ⟨a', ha', ho, bytes⟩ := keep (nD a ha valid (by assumption)) ha
      exact ⟨a', ha', by simpa only [IsDexAcct, dexOf, ho, bytes] using valid,
        (show dexOf a' = dexOf a from congrArg Dex.readBytes bytes) ▸ DM.refl⟩
  refine ⟨stepFacts_core hInv dirty (fun _ _ => keep) af.absent hDirty ?_,
    .of_dirty hR dirty (fun _ _ => keep) (fun k hk _ _ ha ha' hm _ => hIns k hk _ _ ha ha' hm),
    .of_dirty (fun _ => .refl) dirty (fun _ _ => keep) (fun k hk _ _ ha ha' hm _ => hBuf k hk _ _ ha ha' hm),
    fun dA dA' hD hD' isDex _ => by
      obtain ⟨_, hd, _, rel⟩ := readDex hD isDex
      cases Option.some.inj (hd.symm.trans hD')
      exact .ofTrace rel.dexStep, fun direct => af.accounting (clear direct)⟩
  intro dA vA hD hV isDex vault conserved token mintKey owner delegate closeAuth backed
  obtain ⟨vA', hV', vo, vd⟩ := keep (nV vA hV token) hV
  obtain ⟨init, mint, auth, del, bal, -⟩ := spl_eq_of_data_eq vo vd
  obtain ⟨dA', hD', isDex', rel⟩ := readDex hD isDex
  obtain ⟨-, quote, pda, balance⟩ := Prod.mk.inj rel.dex |>.imp_right fun h => (Prod.mk.inj h).imp_right Prod.mk.inj
  have closed : vA'.splCloseAuthOpt = 0 := by simpa only [ChainAcct.splCloseAuthOpt, vd] using closeAuth
  have b1 := congrArg UInt64.toNat bal
  have b2 := congrArg UInt64.toNat balance
  exact ⟨dA', vA', hD', isDex', pda.trans vault, rel.buckets conserved, quote, hV', init.mpr token,
    (mint.trans mintKey).trans quote.symm, auth.trans owner, del.trans delegate, closed, by omega, by omega,
    fun _ => by omega⟩

end PromiseCoreWaveHandlersTrade
open PromiseCoreWaveHandlersTrade

namespace PromiseCoreWaveHandlersTradeCore

/-- Leg table of the portfolio at `p` in state `s`. -/
def legs (s : SvmState) (p : Ptr) (j : Nat) : Leg := Leg.read s (legPtrAt p (.ofNat j))
/-- Portfolio clause of a trade step: header identity kept and `PflExact` carried. -/
structure PP (s t : SvmState) (p : Ptr) : Prop where
  id : ((PortfolioHeader.read t p).magic, (PortfolioHeader.read t p).dex) =
    ((PortfolioHeader.read s p).magic, (PortfolioHeader.read s p).dex)
  locks : PflExact (PortfolioHeader.read s p) (legs s p) →
    PflExact (PortfolioHeader.read t p) (legs t p)

open LeanSVM.Verify.AccountHeaderTactic in
/-- A non-duplicate header outside the fully dirty slots `cpi` survives a frame on those slots plus dirty data. -/
theorem hdr_keep {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {s t : SvmState}
    {cpi dirty : List Nat} (hMem : MemStackOr s t fun x => b.inDirtySlots cpi x ∨ b.inDirtyDataSlots dirty x)
    {i : Fin n} (hi : b.nonDup i = true) (hCpi : i.val ∉ cpi) : AccMemUnchanged s t (b.slotPtr i.val) 88 := by
  apply hMem.accMemUnchanged (bundle_hdr_spanValid b hi)
  rintro x hx (⟨j, hjm, hj, hFull⟩ | hData)
  · have disjoint := TxCommitFrame.slotDisjoint (fun (h : i = j) => hCpi (h ▸ hjm)) hi hj
    have width : (88 : UInt64).toNat = 88 := rfl
    unfold TxCommitFrame.SlotDisjoint at disjoint
    unfold inSlotFull inSpanNat at hFull
    unfold inSpan at hx
    omega
  · exact bundle_hdr_not_inDirtyDataSlots b hi x hx hData
/-- A frame that dirties only account data keeps the 88-byte header of every canonical slot, from any state. -/
theorem hdr_clean {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {s t : SvmState}
    {dirty : List Nat} (frame : MemStackOr s t (b.inDirtyDataSlots dirty)) {i : Fin n} (hnd : b.nonDup i = true) :
    AccMemUnchanged s t (b.slotPtr i.val) 88 :=
  hdr_keep (cpi := []) (fun x hx => frame x fun h => hx (h.imp_right .inr)) hnd List.not_mem_nil
/-- The committed record of a market slot satisfies relation `R` when its typed reads do. -/
theorem mkt_rel {R : Market → Market → Prop} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    (nd : b.nonDup i = true) {m a a' : ChainAcct} {sPost : SvmState} (hm : c.accts (b.key i) = some m)
    (isM : IsMktAcct w.progId m) (rb : TxCommitFrame.SlotReadback b sPost i)
    (hR : R (Market.read b.sPre (b.dataPtr i.val)) (Market.read sPost (b.dataPtr i.val)))
    (ha : c.accts (b.key i) = some a) (ha' : (commitTx c metas signers sPost).accts (b.key i) = some a') :
    R (mktOf a) (mktOf a') := by
  have fm := acctFit b hm isM.2.1
  have mR : mktOf m = Market.read b.sPre (b.dataPtr i.val) := accountEq b hm ▸ Market.readBytes_eq_read_pre b nd fm
  have rm : mktOf _ = Market.read sPost (b.dataPtr i.val) := rb.readStruct (svm_codec Market) fm
  cases Option.some.inj (hm.symm.trans ha)
  cases Option.some.inj (rb.lookup.symm.trans ha')
  exact mR ▸ rm ▸ hR

/-- `DirtyOK` for a committed market slot whose typed read keeps `MktGlobalInv`, magic, dex key and the frozen
    fields. -/
theorem mkt_ok (hInv : w.Inv c) {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    (nd : b.nonDup i = true) {m : ChainAcct} {sPost : SvmState}
    (hm : c.accts (b.key i) = some m) (isM : IsMktAcct w.progId m) (rb : TxCommitFrame.SlotReadback b sPost i)
    (inv : MktGlobalInv (Market.read b.sPre (b.dataPtr i.val)) → MktGlobalInv (Market.read sPost (b.dataPtr i.val)))
    {φ : Type} {F : Market → φ} {canRetire : Bool}
    (keep : ((Market.read sPost (b.dataPtr i.val)).magic, (Market.read sPost (b.dataPtr i.val)).dex,
        mktFrozenFields (Market.read sPost (b.dataPtr i.val)), F (Market.read sPost (b.dataPtr i.val))) =
      ((Market.read b.sPre (b.dataPtr i.val)).magic, (Market.read b.sPre (b.dataPtr i.val)).dex,
        mktFrozenFields (Market.read b.sPre (b.dataPtr i.val)), F (Market.read b.sPre (b.dataPtr i.val)))) :
    DirtyOK w F canRetire c (commitTx c metas signers sPost) (b.key i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hMk, _⟩ := id hInv
  obtain ⟨mg, dex, frozen, kept⟩ := Prod.mk.inj keep |>.imp_right fun h => (Prod.mk.inj h).imp_right Prod.mk.inj
  exact dirtyOK_market hm rb.lookup (accountEq b hm ▸ rb.owner_eq) (accountEq b hm ▸ rb.data_size_eq) isM
    (mkt_rel (R := fun x y => MktKeep F y x) nd hm isM rb ⟨dex, frozen, mg, inv, kept⟩ hm rb.lookup)
    (hMk _ _ hm isM)

/-- A market-sized account is not the account `x` of another size stored at the same key. -/
theorem not_sized {k : Pubkey} {x a : ChainAcct} {sz : UInt64} (hx : c.accts k = some x) (ha : c.accts k = some a)
    (sx : x.data.size = sz.toNat) (isA : IsMktAcct w.progId a) (ne : sz.toNat ≠ Market.size.toNat) : False :=
  ne ((Option.some.inj (hx.symm.trans ha) ▸ sx).symm.trans isA.2.1)

/-- `DirtyOK` for a committed portfolio slot whose typed read satisfies the portfolio clause `PP` against the
    serialized pre-state. -/
theorem pfl_ok (hInv : w.Inv c) {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    (nd : b.nonDup i = true) {a : ChainAcct} {sPost : SvmState}
    (ha : c.accts (b.key i) = some a) (isA : IsPflAcct w.progId a) (rb : TxCommitFrame.SlotReadback b sPost i)
    (pp : PP b.sPre sPost (b.dataPtr i.val)) {φ : Type} {F : Market → φ} {canRetire : Bool} :
    DirtyOK w F canRetire c (commitTx c metas signers sPost) (b.key i) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hPf⟩ := id hInv
  have fp := acctFit b ha isA.2.1
  obtain ⟨hR, lR, -⟩ := portfolioLayout.readBytes_pre b nd fp
  rw [accountEq b ha] at hR lR
  have hR : pflOf a = PortfolioHeader.read b.sPre (b.dataPtr i.val) := hR
  obtain ⟨rh, legs'⟩ := rb.readArray portfolioLayout fp
  have rh : pflOf _ = PortfolioHeader.read sPost (b.dataPtr i.val) := rh
  have sa := (accountEq b ha ▸ rb.data_size_eq : _ = a.data.size)
  refine .of_lookups ha rb.lookup (absurd · (not_mkt (sa.trans isA.2.1))) (fun _ key => ?_)
    (absurd · (not_mkt isA.2.1)) (absurd · (not_retired isA.2.2))
  have key' : (pflOf a).dex = w.dexKey := by
    rw [hR, ← (Prod.mk.inj pp.id).2, ← rh]
    exact key
  have hPreExact : PflExact (PortfolioHeader.read b.sPre (b.dataPtr i.val)) (legs b.sPre (b.dataPtr i.val)) := by
    obtain ⟨hL, hM, hI, hF⟩ := hPf _ _ ha isA key'
    refine ⟨?_, ?_, ?_, fun j hj => (show legOf a j = legs b.sPre (b.dataPtr i.val) j from lR j hj) ▸ hF j hj⟩
    · rw [← hR]
      exact hL.trans (congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (legVal Leg.lockedMm) (lR j (List.mem_range.mp hj))))
    · rw [← hR]
      exact hM.trans (congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (legVal Leg.cachedMm) (lR j (List.mem_range.mp hj))))
    · rw [← hR]
      exact hI.trans (congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (legVal Leg.cachedIm) (lR j (List.mem_range.mp hj))))
  obtain ⟨eL, eM, eI, eF⟩ := pp.locks hPreExact
  refine ⟨?_, ?_, ?_, fun j hj =>
    (show legOf _ j = legs sPost (b.dataPtr i.val) j from legs' j hj).symm ▸ eF j hj⟩
  · unfold PflMmExact TypedChainComposition.legSum
    rw [rh, eL]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      congrArg (legVal Leg.lockedMm) (legs' j (List.mem_range.mp hj)).symm)
  · unfold TypedChainComposition.legSum
    rw [rh, eM]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      congrArg (legVal Leg.cachedMm) (legs' j (List.mem_range.mp hj)).symm)
  · unfold TypedChainComposition.legSum
    rw [rh, eI]
    exact congrArg List.sum (List.map_congr_left fun j hj =>
      congrArg (legVal Leg.cachedIm) (legs' j (List.mem_range.mp hj)).symm)

end PromiseCoreWaveHandlersTradeCore

namespace PromiseCoreWaveHandlersTrade
open PromiseCoreWaveHandlersTradeCore

/-- Facts about one rewritten account. A vault token cannot be rewritten, only the named DEX can
    change, and a market must carry both its protocol relation and its buffer relation. -/
structure TradeKey (w : TypedWorld) (F : Market → φ) (o : LiveOp) (R : Market → Market → Prop)
    (c c' : AccountDb) (dex k : Pubkey) : Prop where
  ok : DirtyOK w F (o == .closeAccount) c c' k
  clear : DirectOp o → ∀ a, c'.accts k = some a → ¬ NativeAccount a
  pre : ∀ a, c.accts k = some a → (k = w.vaultKey → ¬ a.isInitSplTokenV1) ∧
    (IsDexAcct w.progId a → k = dex) ∧ (IsMktAcct w.progId a → ∀ a', c'.accts k = some a' →
      R (mktOf a) (mktOf a') ∧ BufRel (mktOf a) (mktOf a'))

section
variable {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
  {R : Market → Market → Prop} {dex : Pubkey}

theorem TradeKey.portfolio (inv : w.Inv c) (nd : b.nonDup i = true) {p : ChainAcct}
    (old : c.accts (b.key i) = some p) (valid : IsPflAcct w.progId p) (rb : TxCommitFrame.SlotReadback b sPost i)
    (pp : PP b.sPre sPost (b.dataPtr i.val)) :
    TradeKey w F o R c (commitTx c metas signers sPost) dex (b.key i) := by
  refine ⟨pfl_ok inv nd old valid rb pp, ?_, fun a h => ?_⟩
  · exact fun _ => NativeAccount.exclude rb.lookup (rb.data_size_eq.trans
      ((congrArg (·.data.size) (accountEq b old)).trans valid.2.1) ▸ by decide)
  cases Option.some.inj (old.symm.trans h)
  exact ⟨fun _ t => absurd (t.2.1.symm.trans valid.2.1) (by decide),
    fun d => absurd (d.2.1.symm.trans valid.2.1) (by decide), (absurd · (not_mkt valid.2.1))⟩

theorem TradeKey.market (inv : w.Inv c) (nd : b.nonDup i = true) {m : ChainAcct}
    (old : c.accts (b.key i) = some m) (valid : IsMktAcct w.progId m) (rb : TxCommitFrame.SlotReadback b sPost i)
    {D D' : Dex} (dm : DM ok bad buf D D' (Market.read b.sPre (b.dataPtr i.val))
      (Market.read sPost (b.dataPtr i.val)))
    (rel : R (Market.read b.sPre (b.dataPtr i.val)) (Market.read sPost (b.dataPtr i.val)))
    (br : BufRel (Market.read b.sPre (b.dataPtr i.val)) (Market.read sPost (b.dataPtr i.val))) :
    TradeKey w (keptOf true bad buf) o R c (commitTx c metas signers sPost) dex (b.key i) := by
  refine ⟨mkt_ok inv nd old valid rb dm.mktInv dm.mkt, ?_, fun a h => ?_⟩
  · exact fun _ => NativeAccount.exclude rb.lookup (rb.data_size_eq.trans
      ((congrArg (·.data.size) (accountEq b old)).trans valid.2.1) ▸ by decide)
  cases Option.some.inj (old.symm.trans h)
  exact ⟨fun _ t => absurd (t.2.1.symm.trans valid.2.1) (by decide),
    fun d => absurd (d.2.1.symm.trans valid.2.1) (by decide),
    fun _ _ ha => mkt_rel (R := fun x y => R x y ∧ BufRel x y) nd old valid rb ⟨rel, br⟩ old ha⟩

/-- Classify each written slot once. The DEX is discharged here from its typed reads. -/
theorem commit_slots (refl : ∀ M, R M M) (inv : w.Inv c) (nd : b.nonDup i = true) {d : ChainAcct}
    (old : c.accts (b.key i) = some d) (valid : IsDexAcct w.progId d) (rb : TxCommitFrame.SlotReadback b sPost i)
    {M M' : Market} (dm : DM ok bad buf (Dex.read b.sPre (b.dataPtr i.val)) (Dex.read sPost (b.dataPtr i.val)) M M')
    (cover : CreditFrame c (commitTx c metas signers sPost) (fun k => k = b.key i ∨
      TradeKey w (keptOf true bad buf) o R c (commitTx c metas signers sPost) (b.key i) k)) :
    StepBoth (DexBucketsRel ok) R w (keptOf true bad buf) o c (commitTx c metas signers sPost) := by
  have fit := acctFit b old valid.2.1
  have pre : dexOf d = Dex.read b.sPre (b.dataPtr i.val) := accountEq b old ▸ Dex.readBytes_eq_read_pre b nd fit
  have post : dexOf _ = Dex.read sPost (b.dataPtr i.val) := rb.readStruct (svm_codec Dex) fit
  rw [← pre, ← post] at dm
  have own := (accountEq b old ▸ rb.owner_eq : _ = d.owner)
  have sz := (accountEq b old ▸ rb.data_size_eq : _ = d.data.size).trans valid.2.1
  let key := TradeKey w (keptOf true bad buf) o R c (commitTx c metas signers sPost) (b.key i)
  have all (k : Pubkey) (h : k = b.key i ∨ key k) : key k := by
    rcases h with rfl | hk
    · refine ⟨.sized old rb.lookup (valid.2.1 ▸ by decide) (sz ▸ by decide) (sz ▸ by decide)
        (absurd · (not_retired valid.2.2)), fun _ => NativeAccount.exclude rb.lookup (sz ▸ by decide), fun a ha => ?_⟩
      cases Option.some.inj (old.symm.trans ha)
      exact ⟨fun _ t => absurd (t.2.1.symm.trans valid.2.1) (by decide), fun _ => rfl, (absurd · (not_mkt valid.2.1))⟩
    · exact hk
  exact commit_quad_tail refl inv cover (fun direct k h => (all k h).clear direct) old rb.lookup
    ⟨own.trans valid.1, sz, (Prod.mk.inj dm.dex).1.trans valid.2.2⟩ dm
    (fun a ha t h => ((all _ h).pre a ha).1 rfl t)
    (fun a ha d ne h => ne (((all _ h).pre a ha).2.1 d).symm)
    (fun k h => (all k h).ok)
    (fun k h a a' ha ha' m => (((all k h).pre a ha).2.2 m a' ha').1)
    (fun k h a a' ha ha' m => (((all k h).pre a ha).2.2 m a' ha').2)
end

/-- **Commit lift** for handlers that write only the data of slots 0 (dex), 1 (market) and 2 (portfolio). -/
theorem dmpStep {R : Market → Market → Prop} (hRefl : ∀ M, R M M) (hInv : w.Inv c)
    (live : ExitViewAuto.ExistingFunded c metas)
    {b : TxSlotBundle c metas signers ix w.progId 3}
    (nd : ∀ i, b.nonDup i = true) (wr : ∀ i, metaIsWritable metas (b.key i) = true) {d m p : ChainAcct}
    (hd : c.accts (b.key 0) = some d) (hm : c.accts (b.key 1) = some m) (hp : c.accts (b.key 2) = some p)
    (isD : IsDexAcct w.progId d) (isM : IsMktAcct w.progId m) (isP : IsPflAcct w.progId p)
    (frame : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]))
    (post : DmpPost ok bad buf (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) (PortfolioHeader.read b.sPre (b.dataPtr 2))
      (PortfolioHeader.read sPost (b.dataPtr 2)) (fun j => portfolioLayout.readSlot b.sPre (b.dataPtr 2) (.ofNat j))
      fun j => portfolioLayout.readSlot sPost (b.dataPtr 2) (.ofNat j))
    (hMkR : R (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)))
    (hBufR : BufRel (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1))) :
    StepBoth (DexBucketsRel ok) R w (keptOf true bad buf) o c (commitTx c metas signers sPost) := by
  have rb (i : Fin 3) {a : ChainAcct} (ha : c.accts (b.key i) = some a) :=
    (TxCommitFrame.readback_of_header ⟨nd i, wr i⟩ (live.slot (wr i) ha) (hdr_clean frame (nd i))).1
  refine commit_slots hRefl hInv (nd 0) hd isD (rb 0 hd) post.toDM (live.dataCreditFrame frame ?_)
  rintro ⟨_ | _ | _ | j, hj⟩ _
  · exact .inl rfl
  · exact .inr (.market hInv (nd 1) hm isM (rb 1 hm) post.toDM hMkR hBufR)
  · exact .inr (.portfolio hInv (nd 2) hp isP (rb 2 hp) ⟨post.pfl, post.locks⟩)
  · omega
/-- Dex, market, and portfolio authorization + market-status guard for Ops 10, 12, 13, 17. -/
def DmpAuth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (stOk : UInt8 → Prop) : Prop :=
  (∃ d, c.accts (slotKey ms 0) = some d ∧ IsDexAcct w.progId d) ∧
  (∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧ stOk (mktOf m).status) ∧
  (∃ p, c.accts (slotKey ms 2) = some p ∧ IsPflAcct w.progId p)
/-- Op 17 (`ClaimResolved`) DEX bucket relation: at most one residual-only `realizePnl pay 0`, then sweeps. -/
def ClaimResolvedDexRel (D D' : Dex) : Prop :=
  ∃ Dm, DexBucketsEq D Dm ∧ (DexTrace (· = .sweep) Dm D' ∨ ∃ pay : UInt64, 0 < pay.toNat ∧
    pay ≤ Dm.totalResidual ∧ Dm.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
    DexTrace (· = .sweep) { Dm with totalCapital := Dm.totalCapital + pay, totalResidual := Dm.totalResidual - pay } D')
/-- The serialized `(dex, market, portfolio)` prefix after the three ownership checks: typed layout of the three
    data slots, the dirty-byte inclusions, and the commit lift `dmpStep` with its account premises discharged. -/
structure DmpEntry (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 3) (hCpi : VerifyCpiHandler) :
    Prop where
  frame : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  still : MemStackOr b.sPre (b.sPreCpi hCpi) fun _ => False
  dirty : ∀ {i x : UInt64}, i.toNat < 8 → Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) x ∨
    inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x → b.inDirtyDataSlots [0, 1, 2] x
  step : ∀ {R : Market → Market → Prop} (_hR : ∀ M, R M M) {ok : DexOp → Prop} {bad buf : Bool} {o : LiveOp}
    {sPost : SvmState},
    MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]) →
    DmpPost ok bad buf (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1))
      (PortfolioHeader.read b.sPre (b.dataPtr 2)) (PortfolioHeader.read sPost (b.dataPtr 2))
      (fun j => portfolioLayout.readSlot b.sPre (b.dataPtr 2) (.ofNat j))
      (fun j => portfolioLayout.readSlot sPost (b.dataPtr 2) (.ofNat j)) →
    R (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) →
    BufRel (Market.read b.sPre (b.dataPtr 1)) (Market.read sPost (b.dataPtr 1)) →
    StepBoth (DexBucketsRel ok) R w (keptOf true bad buf) o c (commitTx c metas signers sPost)
private structure DmpInfo (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (b : TxSlotBundle c ms sg ix w.progId 3) (hCpi : VerifyCpiHandler) : Prop where
  live : ExitViewAuto.ExistingFunded c ms
  dex : ∃ d, c.accts (b.key 0) = some d ∧ IsDexAcct w.progId d
  mkt : ∃ m, c.accts (b.key 1) = some m ∧ IsMktAcct w.progId m
  pfl : ∃ p, c.accts (b.key 2) = some p ∧ IsPflAcct w.progId p
  nd : ∀ i, b.nonDup i = true
  wr : ∀ i : Fin 3, metaIsWritable ms (b.key i) = true
  entry : DmpEntry w b hCpi
private theorem DmpInfo.auth {w : TypedWorld} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {b : TxSlotBundle c ms sg ix w.progId 3} (I : DmpInfo w c ms sg ix b hCpi)
    {stOk : UInt8 → Prop} (hSt : stOk (Market.read b.sPre (b.dataPtr 1)).status) : DmpAuth w c ms stOk :=
  let ⟨d, hd, isD⟩ := I.dex
  let ⟨m, hm, isM⟩ := I.mkt
  let ⟨p, hp, isP⟩ := I.pfl
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) :=
    accountEq b hm ▸ Market.readBytes_eq_read_pre b (I.nd 1) (acctFit b hm isM.2.1)
  ⟨⟨d, slotKey_eq b (i := 0) ▸ hd, isD⟩, ⟨m, slotKey_eq b (i := 1) ▸ hm, isM, mR ▸ hSt⟩,
    ⟨p, slotKey_eq b (i := 2) ▸ hp, isP⟩⟩
private theorem DmpInfo.dexsRel {w : TypedWorld} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {b : TxSlotBundle c ms sg ix w.progId 3}
    (I : DmpInfo w c ms sg ix b hCpi)
    {Q : Dex → Dex → Prop} (hRefl : ∀ D, Q D D) {sPost : SvmState}
    (fr : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2]))
    (hQ : Q (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0))) :
    DexsRel Q w.progId w.dexKey c (commitTx c ms sg sPost) := by
  obtain ⟨d, hd, isD⟩ := I.dex
  obtain ⟨m, hm, isM⟩ := I.mkt
  obtain ⟨p, hp, isP⟩ := I.pfl
  have af := I.live.dataFrame (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key 2) fr
    (fun i _ => by
      rcases i with ⟨_ | _ | _ | i, hi⟩
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | omega)
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b hd ▸ Dex.readBytes_eq_read_pre b (I.nd 0) (acctFit b hd isD.2.1)
  obtain ⟨d', hd', -, -, -, rd⟩ := Dex.readBytes_commitTx b rfl fr (I.nd 0) hd (isD.2.1 ▸ Nat.le_refl _)
    (I.wr 0) (I.live _ (I.wr 0) _ hd)
  intro dA dA' hD hD' isDex _
  by_cases trk : b.key 0 = w.dexKey
  · cases Option.some.inj ((trk ▸ hd).symm.trans hD)
    cases Option.some.inj ((trk ▸ hd').symm.trans hD')
    exact dR ▸ (show dexOf d' = Dex.read sPost (b.dataPtr 0) from rd) ▸ hQ
  · have nk : ¬ (w.dexKey = b.key 0 ∨ w.dexKey = b.key 1 ∨ w.dexKey = b.key 2) := by
      rintro (e | e | e)
      · exact trk e.symm
      · exact absurd (isDex.2.1.symm.trans (Option.some.inj ((e ▸ hD).symm.trans hm) ▸ isM.2.1)) (by decide)
      · exact absurd (isDex.2.1.symm.trans (Option.some.inj ((e ▸ hD).symm.trans hp) ▸ isP.2.1)) (by decide)
    obtain ⟨d2, h2, -, bytes, -⟩ := af.present w.dexKey dA nk hD
    cases Option.some.inj (h2.symm.trans hD')
    simpa only [dexOf, bytes] using hRefl (dexOf dA)
open Lean in
local elab "ta_priv% " id:ident : term => pure (mkConst (mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
private theorem dmpEntry_full {hCpi : VerifyCpiHandler}
    {k : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM Unit}
    (ctx : CoreTxCtx w c metas signers ix)
    (run : (Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts >>= fun x => do
      (ta_priv% checkDexMarketPortfolio) x.1 x.2.1 x.2.2.1 x.2.2.2.2
      k x) (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ b : TxSlotBundle c metas signers ix w.progId 3, DmpInfo w c metas signers ix b hCpi ∧
      k (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
        .ofNat ix.size⟩, afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + .ofNat ix.size)
        (b.sPreCpi hCpi) = .ok () sPost := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix w.progId hCpi ctx.bounds
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle c metas signers ix w.progId 3 :=
    mkStrictBundle ctx.bounds (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  svm_symexec run using [ta_priv% checkDexMarketPortfolio]
  have hOwnP : readPubkey (b.sPreCpi hCpi) b.progIdPtr = w.progId := (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i) h4 (fun _ _ => rfl) (hO.trans hOwnP) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 howned howned_1 howned_2
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 howned_3 howned_1_1 howned_2_1
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 howned_4 howned_1_2 howned_2_2
  have wr (i : Fin 3) (h : (b.sPreCpi hCpi).readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp h
  have wrAll : ∀ i : Fin 3, metaIsWritable metas (b.key i) = true := fun i => wr i (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := ⟨vd, vm, vp,
    b.lift_disj_data (by decide) (nd 0) (nd 1) (acctFit b hd sd) (acctFit b hm sm),
    b.lift_disj_data (by decide) (nd 0) (nd 2) (acctFit b hd sd) (acctFit b hp sp),
    b.lift_disj_data (by decide) (nd 1) (nd 2) (acctFit b hm sm) (acctFit b hp sp)⟩
  refine ⟨b, ⟨ctx.funded, ⟨d, hd, od, sd, md⟩, ⟨m, hm, om, sm, mm⟩, ⟨p, hp, op, sp, mp⟩, nd, wrAll, ⟨pf,
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x, fun {i x} hi hx => ?_,
    fun {_} hR {_ _ _ _ _} w' p' hMk hBuf => dmpStep hR ctx.inv ctx.funded nd wrAll hd hm hp ⟨od, sd, md⟩
      ⟨om, sm, mm⟩ ⟨op, sp, mp⟩ w' p' hMk hBuf⟩⟩, run⟩
  have leg (h : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
    slotDirty b (nd 2) (by decide) (acctFit b hp sp)
      (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ h))
  rcases hx with (h | h | h | h) | h
  · exact slotDirty b (nd 0) (by decide) (acctFit b hd sd) (inFieldSpans_inSpan vd (by decide) h)
  · exact slotDirty b (nd 1) (by decide) (acctFit b hm sm) (inFieldSpans_inSpan vm (by decide) h)
  · exact slotDirty b (nd 2) (by decide) (acctFit b hp sp) (inFieldSpans_inSpan vp (by decide) h)
  · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
  · exact leg h
/-- **Shared entry** of opcodes 10, 13 and 17: a run that parses three strict accounts and passes
    `checkDexMarketPortfolio` yields the slot bundle with `DmpEntry` and the run of the handler's remainder `k`. -/
theorem dmpEntry {hCpi : VerifyCpiHandler}
    {k : AccountView × AccountView × AccountView × LeanSVM.ByteSlice × Ptr → SolanaM Unit}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (live : ExitViewAuto.ExistingFunded c metas)
    (run : (Input.parseStrict3 ACC_MEM_LO PErr.aliasedAccounts >>= fun x => do
      (ta_priv% checkDexMarketPortfolio) x.1 x.2.1 x.2.2.1 x.2.2.2.2
      k x) (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ b : TxSlotBundle c metas signers ix w.progId 3, DmpEntry w b hCpi ∧
      k (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8,
        .ofNat ix.size⟩, afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + .ofNat ix.size)
        (b.sPreCpi hCpi) = .ok () sPost :=
  let ⟨b, I, h⟩ := dmpEntry_full ⟨hB, hInv, live⟩ run
  ⟨b, I.entry, h⟩
/-- **Shared exit** of opcodes 10, 13 and 17: from the typed context before the final `freeLegIfEmpty`, a `DM`
    step, unchanged header identity and the selected leg's lock balance, through `freeLegIfEmpty` and an optional
    dex/market-only suffix `cS`, to `StepFacts`. -/
theorem DmpEntry.finish {R : Market → Market → Prop} (hR : ∀ M, R M M) {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 3}
    (E : DmpEntry w b hCpi) {i : UInt64} (hi : i.toNat < 8) {sK sF : SvmState} {D1 D2 : Dex} {M1 M2 : Market}
    {H1 : PortfolioHeader} {L1 : Leg}
    (ctx : Ctx b.sPre sK (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D1 M1 H1 L1)
    (dm : DM ok bad buf (Dex.read b.sPre (b.dataPtr 0)) D1 (Market.read b.sPre (b.dataPtr 1)) M1)
    (hp : (H1.magic, H1.dex) =
      ((PortfolioHeader.read b.sPre (b.dataPtr 2)).magic, (PortfolioHeader.read b.sPre (b.dataPtr 2)).dex))
    (lock : LegMove (PortfolioHeader.read b.sPre (b.dataPtr 2)) H1
      (Leg.read b.sPre (legPtrAt (b.dataPtr 2) i)) L1)
    (hFree : freeLegIfEmpty (b.dataPtr 2) i sK = .ok () sF)
    (cS : Ctx sF sPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) D2 M2
      (PortfolioHeader.read sF (b.dataPtr 2)) (Leg.read sF (legPtrAt (b.dataPtr 2) i)))
    (dmS : DM ok bad buf (Dex.read sF (b.dataPtr 0)) D2 (Market.read sF (b.dataPtr 1)) M2)
    (hMkR : InsRel (Market.read b.sPre (b.dataPtr 1)) M2 → R (Market.read b.sPre (b.dataPtr 1)) M2)
    (hLiveOrBuf : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED ∨
      BufRel (Market.read b.sPre (b.dataPtr 1)) M2) :
    StepBoth (DexBucketsRel ok) R w (keptOf true bad buf) o c (commitTx c metas signers sPost) := by
  have pf := E.frame
  obtain ⟨fw, fd, fm, fh, fl⟩ := free_tail pf hi hFree
  rw [fd.trans ctx.rd, fm.trans ctx.rm] at dmS
  have dmTot := dm.trans dmS
  refine E.step hR ((ctx.w.weaken fun _ hx => E.dirty hi (.inl hx)).trans_same ((fw.weaken fun _ hx =>
    E.dirty hi (.inr hx)).trans_same (cS.w.weaken fun _ hx => E.dirty hi (.inl hx)))) ?_
    (cS.rm ▸ hMkR dmTot.ins) (cS.rm ▸ hLiveOrBuf.elim (dmTot.bufRel ·) id)
  rw [cS.rd, cS.rm, cS.rh]
  refine ⟨dmTot, fh.trans ctx.rh ▸ hp, fun h0 => ?_⟩
  have hK : PflExact (PortfolioHeader.read sK (b.dataPtr 2))
      (fun j => Leg.read sK (legPtrAt (b.dataPtr 2) (.ofNat j))) := by
    rw [ctx.rh]
    refine pflExact_move hi (fun j hj hne => Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne).symm ctx)
      ?_ h0
    rw [UInt64.ofNat_toNat]
    exact ctx.rl ▸ lock
  refine pflExact_congr (fun j hj => ?_) (fl hK)
  by_cases e : UInt64.ofNat j = i
  · exact e ▸ cS.rl
  · exact Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Ne.symm e) cS
/-! ## Opcodes 10 and 17 -/

open LeanSVM.Verify.MathSpecs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.AbstractTradeAndLiqSpecs

/-- **`settleAndRefreshLeg` on an active leg** is a `DM` step that keeps header identity and leg activity and moves
    the leg's lock together with the header's aggregate lock. -/
theorem settle_dm {d m p i slot sf : UInt64} {ab : Bool} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (act : L.active ≠ 0) (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p i slot ab s = .ok sf s')
    (hs : (bad || buf) = true → ab = false) (_hRes : M.status ≠ STATUS_RESOLVED ∨ ab = false)
    (hPnl : ok .pnl) (hLos : ok .loser) (hBad : ab = true → ok .badDebt) :
    ∃ D' M' H' L', Ctx s0 s' d m p (legPtrAt p i) D' M' H' L' ∧ DM ok bad buf D D' M M' ∧
      (H'.magic, H'.dex) = (H.magic, H.dex) ∧
      L'.active = L.active ∧ LegMove H H' L L' := by
  obtain ⟨⟨D', M', H', L', -, -, -, -, -, c1, -, hb, hV, -, -, lock, rel⟩, hab⟩ :=
    settleAndRefreshLeg_core pf hi slot ab _ _ sf c.rd c.rm c.rh c.rl hSp
      (fun _ _ _ _ _ h => UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot h).2.2
        (settleFirewallLoss_foot h).2.1))
      (fun _ _ _ _ r h => (realizeWinnerPnl_foot r.1 h).2) h
  obtain ⟨i1, i2, i3⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using lock.identity
  have i3 : L'.active = L.active := i3.trans (congrArg Leg.active c.rl)
  refine ⟨D', M', H', L', c.trans c1, .ofRel rel hb hV
    (fun on => Classical.byContradiction fun ne => Bool.noConfusion ((hs on).symm.trans (hab ne)))
    (fun k hk => by
      rcases hk with rfl | rfl | ⟨rfl, hnz⟩
      · exact hPnl
      · exact hLos
      · exact hBad (hab hnz)),
    Prod.ext i1 i2, i3, ?_, ?_, ?_, ?_⟩
  · simpa only [legVal, i3, act, ↓reduceIte] using (c.rl ▸ lock.balance : L.lockedMm.toNat ≤ _ → _)
  · simpa only [legVal, i3, act, ↓reduceIte] using (c.rl ▸ lock.mmBal : L.cachedMm.toNat ≤ _ → _)
  · simpa only [legVal, i3, act, ↓reduceIte] using (c.rl ▸ lock.imBal : L.cachedIm.toNat ≤ _ → _)
  · exact fun hf h => (c.rl ▸ lock.flatZero) (fun hs => hf (.inr hs)) (h.resolve_left (i3 ▸ act))
private theorem refreshLeg_both_and_auth (w : TypedWorld) {c metas signers ix hCpi sPost}
    (ctx : CoreTxCtx w c metas signers ix)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    StepBoth (DexBucketsRel (opDexOk ix .refreshLeg)) InsRel w (opKept ix .refreshLeg) .refreshLeg c
      (commitTx c metas signers sPost) ∧ DmpAuth w c metas (· ≠ STATUS_RESOLVED) := by
  change handleRefreshLeg _ _ = _ at run
  unfold handleRefreshLeg at run
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  obtain ⟨b, I, run⟩ := dmpEntry_full ctx run
  have E := I.entry
  have pf := E.frame
  svm_symexec run
  peel run with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := E.still.trans_same (cf.to_memStackOr (Nat.le_refl _))
  svm_symexec run using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have c0 := (Ctx.init (s := b.sPre) (d := b.dataPtr 0) (m := b.dataPtr 1) (p := b.dataPtr 2)
    (lp := legPtrAt (b.dataPtr 2) slotIdx)).stackOnly (pf.leg hi) clock
  have live0 : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED := fun e => by
    have hr : Market.read (b.sPreCpi hCpi) (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) :=
      Market.read_eq_of_memStackOr pf.vm E.still fun _ _ h => h
    have hst : (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)).status = STATUS_WINDDOWN := hreq
    rcases hr ▸ hst with h1 | h1
    · exact absurd (e ▸ h1) (by decide)
    · exact absurd (e ▸ h1) (by decide)
  have hAuth := I.auth (stOk := (· ≠ STATUS_RESOLVED)) live0
  have room : 56 ≤ clockPost.stackSp.toNat := Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1
  svm_symexec +split run 2
  case' isTrue => rcases ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  case isTrue.inr | isFalse =>
    obtain ⟨sf, settled, hSettle, hFree⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok run).2
    obtain ⟨D1, M1, H1, L1, c1, dm, hp, -, lock⟩ := settle_dm (ok := opDexOk ix .refreshLeg) pf hi c0
      (c0.rl ▸ (FirstRes.active hfindLegLoop_1 hreq_1 :
        (Leg.read clockPost (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)) ⟨room, cs.2⟩ hSettle
      (fun _ => rfl) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) nofun
    exact ⟨E.finish (fun _ => .refl) hi c1 dm hp lock hFree Ctx.init .refl id (.inl live0), hAuth⟩
  all_goals
    svm_symexec +split run 14 using [mulDiv64CeilSat_foot]
  all_goals first
    | omega
    | (obtain ⟨_, marked, hMark, hStamp⟩ := (bind_ok_iff ..).mp run
       have cP := c0.stackOnly (pf.leg hi) (hframe.to_memStackOr cs.2)
       obtain ⟨legEq, hdrEq, dexEq, othersEq⟩ := bankruptProbe_readback pf.vp pf.vd pf.dp hi hMark hStamp
       have writes := (Leg.set_bankruptMark_memStackOr_struct _ _ _ _ (pf.leg hi).vl hMark).trans_same
         (Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ (pf.leg hi).vl hStamp)
       have dexEq : Dex.read sPost (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := dexEq.trans cP.rd
       have mktEq : Market.read sPost (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) :=
         (Market.read_eq_of_memStackOr pf.vm writes fun _ hx hw =>
           not_inSpan_of_spansDisjoint (pf.leg hi).ml hw hx).trans cP.rm
       refine ⟨E.step (fun _ => .refl) ((cP.w.weaken fun _ h => E.dirty hi (.inl h)).trans_same
         (writes.weaken fun _ h => E.dirty hi (.inr h))) ?_ (mktEq ▸ .refl) (mktEq ▸ .refl), hAuth⟩
       rw [dexEq, mktEq, hdrEq.trans cP.rh]
       refine ⟨.refl, rfl, pflExact_move hi (fun j hj hne => ?_) ?_⟩
       · exact (othersEq _ (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne)).trans
           (Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne).symm cP)
       · rw [UInt64.ofNat_toNat]
         exact legMove_of_fields rfl
           ((congrArg (fun l => (l.active, l.side, l.lockedMm, l.cachedMm, l.cachedIm)) legEq).trans
             (congrArg (fun l => (l.active, l.side, l.lockedMm, l.cachedMm, l.cachedIm)) cP.rl)))
/-- **Opcode 10.** The compiled `handleRefreshLeg` preserves the invariant, the frozen fields and the vault
    ledger inequalities, on the bankruptcy-probe path and on the settle path, and keeps `opKept` and `InsRel`. -/
theorem refreshLeg_both (w : TypedWorld) : HandlerBoth InsRel w .refreshLeg :=
  fun _ _ _ _ _ _ hB hInv _ _ _ run scope =>
    (refreshLeg_both_and_auth w ⟨hB, hInv, scope.funds.existing⟩
      (TypedRefreshDslBridge.handleRefreshLegDsl_ok_imp_old hB (by rfl) (by rfl) run)).1
/-- Compiled `handleRefreshLeg` (`Op 10`) enforces `DmpAuth w c ms (· ≠ STATUS_RESOLVED)`. -/
theorem refreshLeg_auth_spec (w : TypedWorld) {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (live : ExitViewAuto.ExistingFunded c metas)
    (run : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DmpAuth w c metas (· ≠ STATUS_RESOLVED) :=
  (refreshLeg_both_and_auth w ⟨hB, hInv, live⟩ run).2
/-- Carried relation of the resolved-market kernels: bucket sum, identity fields, both zero facts, authed
    buffer invariance, and sweep-only DEX bucket trace. -/
structure Keep (A : Prop) (D D' : Dex) (M M' : Market) : Prop where
  sum : bucketSum D' = bucketSum D
  dex : (D'.magic, D'.quoteMint, D'.vaultPda, D'.vaultBalance) = (D.magic, D.quoteMint, D.vaultPda, D.vaultBalance)
  mkt : (M'.magic, M'.dex, mktFrozenFields M', M'.status, M'.adlLong, M'.adlShort, M'.resolvedNum, M'.resolvedDen,
      keptOf true true false M') =
    (M.magic, M.dex, mktFrozenFields M, M.status, M.adlLong, M.adlShort, M.resolvedNum, M.resolvedDen,
      keptOf true true false M)
  pool : M.realizedPool.toNat = 0 → M'.realizedPool.toNat = 0
  front : M.insFronted.toNat = 0 → M'.insFronted.toNat = 0
  ins : A → M.insurance.toNat ≤ M'.insurance.toNat
  buf : M.bufferAuth ≠ Pubkey.zero → M'.buffer = M.buffer
  bufLe : M'.buffer.toNat ≤ M.buffer.toNat
  dexStep : DexTrace (· = .sweep) D D'

theorem Keep.bufAuth {A : Prop} {D D' : Dex} {M M' : Market} (k : Keep A D D' M M') :
    M'.bufferAuth = M.bufferAuth :=
  congrArg (fun t => t.2.2.1.1.2.2.1) k.mkt

/-- `Keep` is reflexive and transitive, so it is carried through each block of a kernel. -/
theorem Keep.refl {A : Prop} {D : Dex} {M : Market} : Keep A D D M M :=
  ⟨rfl, rfl, rfl, id, id, fun _ => Nat.le_refl _, fun _ => rfl, Nat.le_refl _, .refl _⟩
theorem Keep.trans {A : Prop} {D D1 D2 : Dex} {M M1 M2 : Market} (a : Keep A D D1 M M1)
    (b : Keep A D1 D2 M1 M2) : Keep A D D2 M M2 :=
  ⟨b.sum.trans a.sum, b.dex.trans a.dex, b.mkt.trans a.mkt, b.pool ∘ a.pool, b.front ∘ a.front,
    fun h => Nat.le_trans (a.ins h) (b.ins h), fun h => (b.buf (a.bufAuth ▸ h)).trans (a.buf h),
    Nat.le_trans b.bufLe a.bufLe, a.dexStep.trans b.dexStep⟩

/-- `Keep` on a `RESOLVED` market is a `DM (· = .sweep)` step. -/
theorem Keep.dm {D D' : Dex} {M M' : Market} (k : Keep (M.insuranceAuth ≠ Pubkey.zero) D D' M M')
    (res : M.status = STATUS_RESOLVED) : DM (· = .sweep) true false D D' M M' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, kept⟩ :
      _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [Prod.mk.injEq] using k.mkt
  have e9 : M'.maxFrontBps = M.maxFrontBps := congrArg (·.2.maxFrontBps) e3
  refine ⟨k.dex, fun h => k.sum.trans (h.trans (congrArg (·.2.2.2.toNat) k.dex).symm), fun ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨e5 ▸ a1, e6 ▸ a2, e9 ▸ a3, a4.imp (fun h => UInt64.toNat_inj.mp (k.pool (congrArg UInt64.toNat h)))
      fun h => UInt64.toNat_inj.mp (k.front (congrArg UInt64.toNat h)),
      fun h => UInt64.toNat_inj.mp (k.front (congrArg UInt64.toNat (a5 (e9 ▸ h)))), e4 ▸ e7 ▸ e8 ▸ a6⟩,
    by rw [e1, e2, e3, kept],
    ⟨by rw [e4], Prod.ext e9 (congrArg (·.1.2.1) e3), fun h => absurd res h, fun _ => ⟨k.front, k.ins⟩⟩,
    fun h => absurd res h, k.dexStep⟩

/-- Close `Keep` across one block of typed field updates recorded in the context. -/
local macro "keep_done" : tactic => `(tactic| (
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | rfl | exact id | exact fun _ => rfl | exact fun _ => Nat.le_refl _ | exact Nat.le_refl _ | exact Nat.zero_le _
    | (intro auth
       have orphan := by
         first
         | exact ‹(!!decide (_ = Pubkey.zero) && _) = true›
         | exact ‹!!decide (_ = Pubkey.zero) = true›
       simp [auth] at orphan
       done)
    | (intro auth
       dsimp only at *
       subst_vars
       first
         | omega
         | (rw [MathAuto.toNat_add_eq (by assumption)]
            omega))
    | (dsimp only [bucketSum] at *
       subst_vars
       omega)
    | exact .refl _
    | exact .single ⟨.sweep, rfl, .sweepDustToIns _ (u64_pos_iff.mp (by assumption))
        (UInt64.le_iff_toNat_le.mpr (by assumption)) (by assumption)⟩
    | exact .single ⟨.sweep, rfl, .sweepDustToFee _ (u64_pos_iff.mp (by assumption))
        (UInt64.le_iff_toNat_le.mpr (by assumption)) (by assumption)⟩
    | exact .single ⟨.sweep, rfl, .sweepOrphanIns _ (u64_pos_iff.mp (by assumption))
        (UInt64.le_iff_toNat_le.mpr (by assumption)) (by assumption)⟩
    | exact .single ⟨.sweep, rfl, .sweepOrphanBufToFee _ (u64_pos_iff.mp (by assumption))
        (UInt64.le_iff_toNat_le.mpr (by assumption)) (by assumption)⟩
    | exact .single ⟨.sweep, rfl, .sweepOrphanBufToIns _ (u64_pos_iff.mp (by assumption))
        (UInt64.le_iff_toNat_le.mpr (by assumption)) (by assumption)⟩))

/-- **`sweepResolvedDust`** keeps the bucket sum, the identity fields of dex and market and both zero facts:
    every branch moves one amount between two dex buckets or zeroes `realizedPool` / `insFronted`. -/
theorem sweep_keeps {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (h : sweepResolvedDust d m s = .ok () s') :
    ∃ D' M', Ctx s0 s' d m p lp D' M' H L ∧ Keep (M.insuranceAuth ≠ Pubkey.zero) D D' M M' := by
  have auth : readPubkey s (Market.ptr_insuranceAuth m) = M.insuranceAuth := congrArg Market.insuranceAuth c.rm
  unfold sweepResolvedDust at h
  ctx_peel_step h
  split at h
  case isFalse =>
    fin
    exact ⟨_, _, c, .refl⟩
  iterate 3 ctx_peel_step h
  rw [auth] at h
  extract_lets jpS at h
  have hjpS {s1 : SvmState} {D1 : Dex} {M1 : Market} (c : Ctx s0 s1 d m p lp D1 M1 H L)
      (k : Keep (M.insuranceAuth ≠ Pubkey.zero) D D1 M M1) (h : jpS () s1 = .ok () s') :
      ∃ D' M', Ctx s0 s' d m p lp D' M' H L ∧ Keep (M.insuranceAuth ≠ Pubkey.zero) D D' M M' := by
    dsimp only [jpS] at h
    ctx_peel_step h
    have bAuth : readPubkey s1 (Market.ptr_bufferAuth m) = M1.bufferAuth := congrArg Market.bufferAuth c.rm
    rw [bAuth] at h
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      fin
      exact ⟨_, _, c, k.trans (by first | exact .refl | keep_done)⟩
  clear_value jpS
  split at h
  case' isTrue.isTrue =>
    iterate 2 ctx_peel_step h
    split at h
  case' isTrue.isTrue.isFalse => split at h
  case' isTrue.isTrue.isTrue | isTrue.isTrue.isFalse.isTrue | isTrue.isTrue.isFalse.isFalse =>
    iterate 2 ctx_peel_step h
  all_goals
    obtain ⟨D1, M1, c, k⟩ : ∃ D1 M1, Ctx s0 _ d m p lp D1 M1 H L ∧
        Keep (M.insuranceAuth ≠ Pubkey.zero) D D1 M M1 :=
      ⟨_, _, c, by first | exact .refl | keep_done⟩
    repeat' (first | ctx_peel_step h | split at h)
  all_goals first
    | exact hjpS c (k.trans (by first | exact .refl | keep_done)) h
    | (fin
       exact ⟨_, _, c, k⟩)

private theorem dustAux (hi hb hr : Bool) (D D' : Dex) (M : Market) :
    (dustSweepSpec hi hb hr D M).2 = (dustSweepSpec hi hb hr D' M).2 ∧
    (dustSweepSpec hi hb hr D M).2.totalPosPnl = M.totalPosPnl ∧
    (dustSweepSpec hi hb hr D M).2.buffer.toNat ≤ M.buffer.toNat ∧
    (hb = true → (dustSweepSpec hi hb hr D M).2.buffer = M.buffer) := by
  have s1 (A B : Dex) (X : Market) : (stageResidual hi hr A X).2 = (stageResidual hi hr B X).2 ∧
      (stageResidual hi hr A X).2.totalPosPnl = X.totalPosPnl ∧ (stageResidual hi hr A X).2.buffer = X.buffer := by
    dsimp only [stageResidual]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  have s2 (A B : Dex) (X : Market) : (stageOrphanIns hi hr A X).2 = (stageOrphanIns hi hr B X).2 ∧
      (stageOrphanIns hi hr A X).2.totalPosPnl = X.totalPosPnl ∧ (stageOrphanIns hi hr A X).2.buffer = X.buffer := by
    dsimp only [stageOrphanIns]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  have s3 (A B : Dex) (X : Market) : (stageOrphanBuf hi hb hr A X).2 = (stageOrphanBuf hi hb hr B X).2 ∧
      (stageOrphanBuf hi hb hr A X).2.totalPosPnl = X.totalPosPnl ∧
      (stageOrphanBuf hi hb hr A X).2.buffer.toNat ≤ X.buffer.toNat ∧
      (hb = true → (stageOrphanBuf hi hb hr A X).2.buffer = X.buffer) := by
    by_cases ht : hb = true
    · subst ht
      dsimp only [stageOrphanBuf]
      rw [Bool.not_true, Bool.false_and, ite_eq_right Bool.false_ne_true]
      exact ⟨rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
    · dsimp only [stageOrphanBuf]
      repeat' split
      all_goals refine ⟨rfl, rfl, ?_, fun h => absurd h ht⟩
      all_goals first | exact Nat.zero_le _ | exact Nat.le_refl _
  dsimp only [dustSweepSpec]
  have ⟨e1, p1, b1⟩ := s1 D D' M
  have ⟨e2, p2, b2⟩ := s2 (stageResidual hi hr D M).1 (stageResidual hi hr D' M).1 (stageResidual hi hr D M).2
  have ⟨e3, p3, b3, b4⟩ := s3
    (stageOrphanIns hi hr (stageResidual hi hr D M).1 (stageResidual hi hr D M).2).1
    (stageOrphanIns hi hr (stageResidual hi hr D' M).1 (stageResidual hi hr D' M).2).1
    (stageOrphanIns hi hr (stageResidual hi hr D M).1 (stageResidual hi hr D M).2).2
  exact ⟨e3.trans (congrArg (fun x => (stageOrphanBuf hi hb hr
      (stageOrphanIns hi hr (stageResidual hi hr D' M).1 (stageResidual hi hr D' M).2).1 x).2)
      (e2.trans (congrArg (fun x => (stageOrphanIns hi hr (stageResidual hi hr D' M).1 x).2) e1))),
    p3.trans (p2.trans p1), Nat.le_trans b3 (Nat.le_of_eq (congrArg UInt64.toNat (b2.trans b1))),
    fun h => (b4 h).trans (b2.trans b1)⟩

/-- `dustSweepSpec`'s market output is independent of `D`, keeps `totalPosPnl`, and never raises `buffer`. -/
theorem dustSweepSpec_indep (hi hb hr : Bool) (D D' : Dex) (M : Market) :
    (dustSweepSpec hi hb hr D M).2 = (dustSweepSpec hi hb hr D' M).2 :=
  (dustAux hi hb hr D D' M).1

theorem dustSweepSpec_props (hi hb hr : Bool) (D : Dex) (M : Market) :
    (dustSweepSpec hi hb hr D M).2.totalPosPnl = M.totalPosPnl ∧
    (dustSweepSpec hi hb hr D M).2.buffer.toNat ≤ M.buffer.toNat :=
  ⟨(dustAux hi hb hr D D M).2.1, (dustAux hi hb hr D D M).2.2.1⟩

theorem dustSweepSpec_buf (hi hr : Bool) (D : Dex) (M : Market) :
    (dustSweepSpec hi true hr D M).2.buffer = M.buffer :=
  (dustAux hi true hr D D M).2.2.2 rfl

private theorem eq_zero_of_not_gt {x : UInt64} (h : ¬ x > 0) : x = 0 :=
  UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun a => h (UInt64.lt_iff_toNat_lt.mpr a))

/-- Exact market-record output of `sweepResolvedDust` on any `STATUS_RESOLVED` market. -/
theorem sweep_dust_spec {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hRes : M.status = STATUS_RESOLVED) (h : sweepResolvedDust d m s = .ok () s') :
    Market.read s' m = if M.totalPosPnl = 0 then
      (dustSweepSpec (decide (M.insuranceAuth ≠ Pubkey.zero)) (decide (M.bufferAuth ≠ Pubkey.zero))
        (decide (M.rewardRecipient ≠ Pubkey.zero)) D M).2 else M := by
  have auth : readPubkey s (Market.ptr_insuranceAuth m) = M.insuranceAuth := congrArg Market.insuranceAuth c.rm
  have rewR : readPubkey s (Market.ptr_rewardRecipient m) = M.rewardRecipient := congrArg Market.rewardRecipient c.rm
  unfold sweepResolvedDust at h
  ctx_peel_step h
  split at h
  case isFalse hNp =>
    fin
    have hnz : M.totalPosPnl ≠ 0 := fun h0 => hNp (by simp [h0])
    rw [c.rm, ite_eq_right hnz]
  case isTrue hPz =>
    have hp0 : M.totalPosPnl = 0 := by simpa [c.rm] using hPz
    rw [ite_eq_left hp0]
    iterate 3 ctx_peel_step h
    rw [auth, rewR] at h
    extract_lets jpS at h
    have hjpS {s1 : SvmState} {D1 : Dex} {M1 : Market} (c : Ctx s0 s1 d m p lp D1 M1 H L)
        (hb : M1.bufferAuth = M.bufferAuth) (h : jpS () s1 = .ok () s') :
        Market.read s' m = (stageOrphanBuf (decide (M.insuranceAuth ≠ Pubkey.zero))
          (decide (M.bufferAuth ≠ Pubkey.zero)) (decide (M.rewardRecipient ≠ Pubkey.zero)) D1 M1).2 := by
      dsimp only [jpS] at h
      ctx_peel_step h
      have bAuth : readPubkey s1 (Market.ptr_bufferAuth m) = M1.bufferAuth := congrArg Market.bufferAuth c.rm
      rw [bAuth, hb] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        rw [c.rm]
        dsimp only [stageOrphanBuf]
        simp only [Bool.not_not, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at *
        all_goals try simp only [*, ne_eq, decide_true, decide_false, not_true_eq_false, not_false_eq_true,
          Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false]
    clear_value jpS
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      first
      | exact absurd (beq_iff_eq.mpr hRes) (by assumption)
      | (have hj := hjpS c rfl h
         rw [hj]
         dsimp only [dustSweepSpec, stageResidual, stageOrphanIns]
         simp only [Bool.not_not, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
           decide_eq_false_iff_not, ne_eq, Classical.not_not] at *
         all_goals first
           | exact absurd (And.left (by assumption : _ = Pubkey.zero ∧ ¬_ = Pubkey.zero)) (by assumption)
           | exact absurd (by assumption : _ = Pubkey.zero)
               (And.right (by assumption : _ = Pubkey.zero ∧ ¬_ = Pubkey.zero))
           | exact absurd ⟨by assumption, by assumption⟩ (by assumption : ¬(_ = Pubkey.zero ∧ ¬_ = Pubkey.zero))
           | simp only [*, ↓reduceIte, decide_true, decide_false, not_true_eq_false, not_false_eq_true,
               true_and, false_and])

/-- What `ClaimResolved` does to a market: `InsRel`, and either unchanged or `BufResolvedSweepM`. -/
def ClaimRel (M M' : Market) : Prop := InsRel M M' ∧ (M' = M ∨ BufResolvedSweepM M M')

theorem ClaimRel.refl (M : Market) : ClaimRel M M := ⟨.refl, .inl rfl⟩

private theorem claimResolved_both_and_dex (w : TypedWorld) {ch metas signers ix hCpi sPost}
    (ctx : CoreTxCtx w ch metas signers ix)
    (h : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi ch metas signers ix w.progId hCpi) = .ok () sPost) :
    StepBoth (DexBucketsRel (opDexOk ix .claimResolved)) ClaimRel w (keptOf true true false) .claimResolved
      ch (commitTx ch metas signers sPost) ∧
      DexsRel ClaimResolvedDexRel w.progId w.dexKey ch (commitTx ch metas signers sPost) ∧
      DmpAuth w ch metas (· = STATUS_RESOLVED) := by
  have hDef : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi ch metas signers ix w.progId hCpi) =
      (do
        let (dex, mkt, pfl, ixS, pid) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.claimPayoutHandler.run (SolanaM.pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dex mkt pfl, ixS, pid⟩
        let mid ← Market.get_marketId (AccountView.dataPtr mkt)
        let slotIdx ← findLegLoop (AccountView.dataPtr pfl) mid 0
        freeLegIfEmpty (AccountView.dataPtr pfl) slotIdx
        sweepResolvedDust (AccountView.dataPtr dex) (AccountView.dataPtr mkt))
      (serializeTxWithCpi ch metas signers ix w.progId hCpi) := rfl
  rw [hDef] at h
  have hv := serializeTxWithCpi_valid_input_of_bounds ch metas signers ix w.progId hCpi ctx.bounds
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, s1, hParse, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, nd0, nd1, nd2⟩ := hv.parseStrict3_ok hParse
  let b : TxSlotBundle ch metas signers ix w.progId 3 := mkStrictBundle ctx.bounds (txAccSpecs_length .. ▸ h3) fun i => by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega
  have nd : ∀ i, b.nonDup i = true := fun _ => rfl
  obtain ⟨_, sMid, hPayout, h⟩ := (bind_ok_iff ..).mp h
  have hPayout' : Core.Impl.claimPayoutHandler.run (SolanaM.pure 0)
      ⟨LeanSVM.Verify.DslEvent.slot3 (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2),
       TxBuilderAuto.ixSlice b, b.progIdPtr⟩ (b.sPreCpi hCpi) = .ok () sMid := hPayout
  obtain ⟨_, hWrD, hWrM, hWrP, hOwnD, hOwnM, hOwnP, hSzD, hSzM, hSzP, hMagD, hMagM, hMagP,
    _, _, _, _, _, hRes, _, _, _, _, _, _, _, _, _⟩ :=
    ClaimResolvedDslSpec.claimPayout_run_backward hPayout'
  have hOwnP0 : readPubkey (b.sPreCpi hCpi) b.progIdPtr = w.progId :=
    (b.sPreCpi_readPubkey hCpi _).trans b.lift_progId
  have acct (i : Fin 3) {sz : UInt64} {magic : UInt32}
      (hO : accOwner (b.sPreCpi hCpi) (b.slotPtr i.val) = readPubkey (b.sPreCpi hCpi) b.progIdPtr)
      (hLn : (b.sPreCpi hCpi).readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = sz)
      (hMg : (b.sPreCpi hCpi).readU32 (b.dataPtr i.val) = magic) (h4 : 4 ≤ sz.toNat := by decide) :=
    b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) (nd i) h4 (fun _ _ => rfl) (hO.trans hOwnP0) hLn hMg
  obtain ⟨d, hd, od, sd, md, vd⟩ := acct 0 hOwnD hSzD (by simpa [Dex.read, TxSlotBundle.dataPtr, u64_add_0] using hMagD)
  obtain ⟨m, hm, om, sm, mm, vm⟩ := acct 1 hOwnM hSzM
    (by simpa [Market.read, TxSlotBundle.dataPtr, u64_add_0] using hMagM)
  obtain ⟨p, hp, op, sp, mp, vp⟩ := acct 2 hOwnP hSzP
    (by simpa [PortfolioHeader.read, TxSlotBundle.dataPtr, u64_add_0] using hMagP)
  have wr (i : Fin 3) (hW : (b.sPreCpi hCpi).readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      metaIsWritable metas (b.key i) = true := (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp hW
  have wrAll : ∀ i : Fin 3, metaIsWritable metas (b.key i) = true := fun i => wr i (by
    rcases i with ⟨_ | _ | _ | n, hn⟩
    all_goals first | assumption | omega)
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := ⟨vd, vm, vp,
    b.lift_disj_data (by decide) (nd 0) (nd 1) (acctFit b hd sd) (acctFit b hm sm),
    b.lift_disj_data (by decide) (nd 0) (nd 2) (acctFit b hd sd) (acctFit b hp sp),
    b.lift_disj_data (by decide) (nd 1) (nd 2) (acctFit b hm sm) (acctFit b hp sp)⟩
  have I : DmpInfo w ch metas signers ix b hCpi :=
    ⟨ctx.funded, ⟨d, hd, od, sd, md⟩, ⟨m, hm, om, sm, mm⟩, ⟨p, hp, op, sp, mp⟩, nd, wrAll, ⟨pf,
      fun x _ => congrFun (b.sPreCpi_mem hCpi) x, fun {i x} hi hx => by
        have leg (hL : inSpan (legPtrAt (b.dataPtr 2) i) Leg.size x) : b.inDirtyDataSlots [0, 1, 2] x :=
          slotDirty b (nd 2) (by decide) (acctFit b hp sp)
            (legLayout.elemSpan_sub_totalSpan vp hi ((legLayout_ptr _ i).symm ▸ hL))
        rcases hx with (h | h | h | h) | h
        · exact slotDirty b (nd 0) (by decide) (acctFit b hd sd) (inFieldSpans_inSpan vd (by decide) h)
        · exact slotDirty b (nd 1) (by decide) (acctFit b hm sm) (inFieldSpans_inSpan vm (by decide) h)
        · exact slotDirty b (nd 2) (by decide) (acctFit b hp sp) (inFieldSpans_inSpan vp (by decide) h)
        · exact leg (inFieldSpans_inSpan (pf.leg hi).vl (by decide) h)
        · exact leg h,
      fun {_} hR {_ _ _ _ _} w' p' hMk hBuf => dmpStep hR ctx.inv ctx.funded nd wrAll hd hm hp ⟨od, sd, md⟩
        ⟨om, sm, mm⟩ ⟨op, sp, mp⟩ w' p' hMk hBuf⟩⟩
  have E := I.entry
  have room0 : MathSpecs.StackRoom (b.sPreCpi hCpi) 8 := ⟨show 8 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨slotIdx, pay, hi, _, hPayNat, hPayR, hPayD, hCapP, hCapD, hPnlT, cMid, hFind2⟩ :=
    ClaimResolvedDslSpec.claimPayout_ctx hPayout' pf room0
  have f : Frame (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
    (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) := pf.leg hi
  have cPre := (Ctx.init (s := b.sPre) (d := AccountView.dataPtr (b.slotPtr 0)) (m := AccountView.dataPtr (b.slotPtr 1))
    (p := AccountView.dataPtr (b.slotPtr 2)) (lp := legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).stackOnly
      f E.still
  have hPreD : Dex.read (b.sPreCpi hCpi) (AccountView.dataPtr (b.slotPtr 0)) =
      Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) := cPre.rd
  have hPreM : Market.read (b.sPreCpi hCpi) (AccountView.dataPtr (b.slotPtr 1)) =
      Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) := cPre.rm
  have hPreH : PortfolioHeader.read (b.sPreCpi hCpi) (AccountView.dataPtr (b.slotPtr 2)) =
      PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) := cPre.rh
  have hPreL : Leg.read (b.sPreCpi hCpi) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) =
      Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) := cPre.rl
  rw [hPreM, hPreL] at hPayNat
  rw [hPreM] at hPayR hFind2
  rw [hPreD] at hPayD hCapD
  rw [hPreH] at hCapP
  rw [hPreM, hPreL] at hPnlT
  rw [hPreD, hPreM, hPreH, hPreL] at cMid
  have cPost : Ctx b.sPre sMid (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
      (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)
      { Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) with
        totalCapital := (Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0))).totalCapital + pay,
        totalResidual := (Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0))).totalResidual - pay }
      { Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) with
        totalPosPnl := (Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1))).totalPosPnl -
          (Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).posPnl,
        realizedPool := (Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1))).realizedPool - pay }
      { PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) with
        capital := (PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2))).capital + pay }
      { Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) with posPnl := 0 } :=
    ⟨cMid.rd, cMid.rm, cMid.rh, cMid.rl, (E.still.weaken fun _ h => False.elim h).trans_same cMid.w⟩
  generalize hD : Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) = D0 at cPost hPayD hCapD
  generalize hM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) = M0 at cPost hPayNat hPayR hPnlT hFind2
  generalize hH : PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) = H0 at cPost hCapP
  generalize hL : Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) = L0 at cPost hPayNat hPnlT
  have res0 : M0.status = STATUS_RESOLVED := by
    rw [← hM, ← hPreM]
    exact hRes
  have hAuth : DmpAuth w ch metas (· = STATUS_RESOLVED) := I.auth (hM ▸ res0)
  have finCR (claimed pay : UInt64) {sK sF : SvmState} {Dk : Dex} {Mk : Market} {Hk : PortfolioHeader} {Lk : Leg}
      (cK : Ctx b.sPre sK (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
        (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (b.dataPtr 2) slotIdx) Dk Mk Hk Lk)
      (dmP : DM (opDexOk ix .claimResolved) true false D0 Dk M0 Mk)
      (hDexP : ClaimResolvedDexRel D0 Dk)
      (hMkEq : Mk = { M0 with realizedPool := M0.realizedPool - pay, totalPosPnl := M0.totalPosPnl - claimed })
      (hCl : claimed.toNat ≤ M0.totalPosPnl.toNat)
      (hPayEq : pay = if M0.resolvedDen = 0 then 0 else
        UInt64.ofNat (claimed.toNat * M0.resolvedNum.toNat / M0.resolvedDen.toNat))
      (hkId : (Hk.magic, Hk.dex) = (H0.magic, H0.dex))
      (hkLock : (Hk.totalLockedMm, Hk.totalMm, Hk.totalIm) = (H0.totalLockedMm, H0.totalMm, H0.totalIm))
      (hLegLock : (Lk.active, Lk.side, Lk.lockedMm, Lk.cachedMm, Lk.cachedIm) =
        (L0.active, L0.side, L0.lockedMm, L0.cachedMm, L0.cachedIm))
      (hFreeK : freeLegIfEmpty (AccountView.dataPtr (b.slotPtr 2)) slotIdx sK = .ok () sF)
      (hSweep : sweepResolvedDust (b.dataPtr 0) (b.dataPtr 1) sF = .ok () sPost) :
      StepBoth (DexBucketsRel (opDexOk ix .claimResolved)) ClaimRel w (keptOf true true false) .claimResolved
        ch (commitTx ch metas signers sPost) ∧
        DexsRel ClaimResolvedDexRel w.progId w.dexKey ch (commitTx ch metas signers sPost) ∧
        DmpAuth w ch metas (· = STATUS_RESOLVED) := by
    obtain ⟨D', M', cS, kS⟩ := sweep_keeps f Ctx.init hSweep
    have fr := free_tail pf hi hFreeK
    have resS : (Market.read sF (b.dataPtr 1)).status = STATUS_RESOLVED :=
      (congrArg Market.status (fr.2.2.1.trans cK.rm)).trans (dmP.ins.st.mpr res0)
    have cSF : Ctx sF sF (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
        (Dex.read sF (b.dataPtr 0)) Mk (PortfolioHeader.read sF (b.dataPtr 2))
        (Leg.read sF (legPtrAt (b.dataPtr 2) slotIdx)) :=
      ⟨rfl, fr.2.2.1.trans cK.rm, rfl, rfl, MemStackOr.refl _ _⟩
    have hSwM := sweep_dust_spec f cSF (hMkEq ▸ dmP.ins.st.mpr res0) hSweep
    have hTot : M'.totalPosPnl = Mk.totalPosPnl := by
      rw [← cS.rm, hSwM]
      split
      · exact (dustSweepSpec_props _ _ _ _ _).1
      · rfl
    have hBufLe : M'.buffer.toNat ≤ M0.buffer.toNat := by
      have hb0 : Mk.buffer = M0.buffer := hMkEq ▸ rfl
      rw [← hb0, ← cS.rm, hSwM]
      split
      · exact (dustSweepSpec_props _ _ _ _ _).2
      · exact Nat.le_refl _
    have hClaimed : M0.totalPosPnl.toNat - M'.totalPosPnl.toNat = claimed.toNat := by
      rw [hTot, hMkEq]
      dsimp only
      rw [MathAuto.toNat_sub_eq hCl]
      omega
    have hPre : bufPreSweepM M0 M' = Mk := by
      have hnw : M0.status ≠ STATUS_WINDDOWN := by
        rw [res0]
        decide
      dsimp only [bufPreSweepM]
      rw [ite_eq_right hnw, hClaimed, ← hPayEq, hMkEq]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt, MathAuto.toNat_sub_eq hCl]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) M0.totalPosPnl.toNat_lt
    have dmS' : DM (opDexOk ix .claimResolved) true false (Dex.read sK (b.dataPtr 0)) D'
        (Market.read sK (b.dataPtr 1)) M' :=
      fr.2.1 ▸ fr.2.2.1 ▸ (kS.dm resS).mono fun _ (hk : _ = DexOp.sweep) =>
        (Or.inr hk : opDexOk ix .claimResolved _)
    have hdm := dmP.trans (cK.rd ▸ cK.rm ▸ dmS')
    have hSw : BufResolvedSweepM M0 M' := by
      refine ⟨.inr res0, hdm.ins.st.mpr res0, fun h0 => ?_, hBufLe, ?_⟩
      · exact (hdm.ins.res res0).1 (h0.resolve_left (not_not_intro res0))
      · refine ⟨?_, ?_⟩
        · rw [hTot, hMkEq]
          exact MathAuto.toNat_sub_eq hCl ▸ Nat.sub_le _ _
        · rw [hPre]
          have heq := cS.rm.symm.trans hSwM
          rw [heq]
          split
          · exact dustSweepSpec_indep _ _ _ (Dex.read sF (b.dataPtr 0)) (Dex.readBytes ByteArray.empty) Mk
          · rfl
    have hBufAuth : M'.bufferAuth = M0.bufferAuth :=
      kS.bufAuth.trans ((congrArg Market.bufferAuth (fr.2.2.1.trans cK.rm)).trans (by rw [hMkEq]))
    have hDexRel : DexsRel ClaimResolvedDexRel w.progId w.dexKey ch (commitTx ch metas signers sPost) := by
      refine I.dexsRel (fun D => ⟨D, rfl, .inl (.refl _)⟩) ((cK.w.weaken fun _ hx =>
        E.dirty hi (.inl hx)).trans_same ((fr.1.weaken fun _ hx => E.dirty hi (.inr hx)).trans_same
        (cS.w.weaken fun _ hx => E.dirty hi (.inl hx)))) ?_
      change ClaimResolvedDexRel (Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)))
        (Dex.read sPost (AccountView.dataPtr (b.slotPtr 0)))
      have hFrD : Dex.read sF (AccountView.dataPtr (b.slotPtr 0)) = Dex.read sK (AccountView.dataPtr (b.slotPtr 0)) :=
        fr.2.1
      rw [hD, cS.rd]
      have hSwD : DexTrace (· = .sweep) Dk D' := cK.rd ▸ hFrD ▸ kS.dexStep
      rcases hDexP with ⟨Dm, eq, tr | ⟨p0, hp0, hr0, hc0, tr⟩⟩
      · exact ⟨Dm, eq, .inl (tr.trans hSwD)⟩
      · exact ⟨Dm, eq, .inr ⟨p0, hp0, hr0, hc0, tr.trans hSwD⟩⟩
    subst hD hM hH hL
    exact ⟨E.finish ClaimRel.refl hi cK dmP hkId (legMove_of_fields hkLock hLegLock)
      hFreeK cS ((kS.dm resS).mono fun _ (hk : _ = DexOp.sweep) => show opDexOk ix .claimResolved _ from Or.inr hk)
      (fun _ => ⟨hdm.ins, .inr hSw⟩)
      (.inr ⟨fun _ => hSw.2.1, .inl (.inl (hSw.2.1.trans res0.symm)), hBufAuth,
        fun h => absurd hSw.2.1 h, fun _ => .inr hSw⟩), hDexRel, hAuth⟩
  obtain ⟨mid2, sMid2, hMid2, h⟩ := (bind_ok_iff ..).mp h
  simp only [Market.get_marketId, loadU64, rawLoadU64, SvmStep.ok.injEq] at hMid2
  rcases hMid2 with ⟨hMidEq, hSM2⟩
  rw [← hSM2] at h
  have hMidSame : mid2 = M0.marketId := by
    rw [← hMidEq]
    exact congrArg Market.marketId cPost.rm
  rw [hMidSame] at h
  obtain ⟨slotIdx2, sFind2, hF2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hIdx2, hSF2⟩ := SvmStep.ok.inj (hF2.symm.trans hFind2)
  rw [hIdx2, hSF2] at h
  obtain ⟨_, sF, hFree, hSweep⟩ := (bind_ok_iff ..).mp h
  have hPayFormula : pay = if M0.resolvedDen = 0 then 0 else
      UInt64.ofNat (L0.posPnl.toNat * M0.resolvedNum.toNat / M0.resolvedDen.toNat) := by
    by_cases hDen0 : M0.resolvedDen = 0
    · rw [ite_eq_left hDen0] at hPayNat ⊢
      exact UInt64.toNat_inj.mp hPayNat
    · rw [ite_eq_right hDen0] at hPayNat ⊢
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hPayNat ▸ pay.toNat_lt), hPayNat]
  have hPnlLe : L0.posPnl.toNat ≤ M0.totalPosPnl.toNat := UInt64.le_iff_toNat_le.mp hPnlT
  by_cases hPayPos : pay > 0
  · have hPayRes : pay.toNat ≤ M0.realizedPool.toNat := UInt64.le_iff_toNat_le.mp hPayR
    have hPayDex : pay.toNat ≤ D0.totalResidual.toNat := UInt64.le_iff_toNat_le.mp hPayD
    have st := DexStep.realizePnl pay 0 (Nat.lt_of_lt_of_le (u64_pos_iff.mp hPayPos) (Nat.le_add_right _ _))
      hPayD UInt64.zero_le (by simpa only [UInt64.toNat_zero, Nat.add_zero] using hCapD)
    rw [UInt64.add_zero, UInt64.sub_zero] at st
    let dm1 : DM (opDexOk ix .claimResolved) true false D0
        { D0 with totalCapital := D0.totalCapital + pay, totalResidual := D0.totalResidual - pay }
        M0 { M0 with realizedPool := M0.realizedPool - pay, totalPosPnl := M0.totalPosPnl - L0.posPnl } :=
      ⟨rfl, fun hb => by
          dsimp only [TxSlotBundle.dataPtr, DexBucketsConserved] at *
          rw [MathAuto.toNat_add_eq hCapD, MathAuto.toNat_sub_eq hPayDex]
          omega,
        fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨a1, a2, a3, a4.imp_left fun h0 => by
          rw [h0, UInt64.toNat_zero] at hPayRes
          exact absurd (u64_pos_iff.mp hPayPos) (by omega), a5, a6⟩,
        rfl, .ofEq rfl, fun _ => .ofEq rfl, Star.single ⟨.pnl, .inl rfl, st⟩⟩
    have hDex1 : ClaimResolvedDexRel D0
        { D0 with totalCapital := D0.totalCapital + pay, totalResidual := D0.totalResidual - pay } :=
      ⟨D0, rfl, .inr ⟨pay, u64_pos_iff.mp hPayPos, hPayD, hCapD, .refl _⟩⟩
    exact finCR L0.posPnl pay cPost dm1 hDex1 rfl hPnlLe hPayFormula rfl rfl rfl hFree hSweep
  · have hPay0 : pay = 0 := eq_zero_of_not_gt hPayPos
    rw [hPay0, UInt64.add_zero, UInt64.sub_zero] at cPost
    exact finCR L0.posPnl 0 cPost
      ⟨rfl, id, fun hM0 => by simpa [MktGlobalInv, UInt64.sub_zero] using hM0, rfl, .ofEq rfl, fun _ => .ofEq rfl,
        .refl _⟩
      ⟨D0, rfl, .inl (.refl _)⟩ (by simp [UInt64.sub_zero]) hPnlLe (hPay0 ▸ hPayFormula) rfl rfl rfl hFree hSweep
/-- **Opcode 17.** The compiled `handleClaimResolved` preserves the invariant, the frozen fields and the vault
    ledger inequalities: the payout moves `pay` from residual to capital, then `freeLegIfEmpty` and
    `sweepResolvedDust` run. Every market keeps `opKept` and steps by `ClaimRel`. -/
theorem claimResolved_both (w : TypedWorld) : HandlerBoth ClaimRel w .claimResolved :=
  fun _ _ _ _ _ _ hB hInv _ _ _ h scope =>
    (claimResolved_both_and_dex w ⟨hB, hInv, scope.funds.existing⟩ h).1
/-- Compiled `handleClaimResolved` (`Op 17`) moves DEX payout strictly from residual (`fromIns = 0`) + sweeps
    and enforces `DmpAuth w c ms (· = STATUS_RESOLVED)`. -/
theorem claimResolved_dex_auth_spec (w : TypedWorld) {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (live : ExitViewAuto.ExistingFunded c metas)
    (h : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DexsRel ClaimResolvedDexRel w.progId w.dexKey c (commitTx c metas signers sPost) ∧
      DmpAuth w c metas (· = STATUS_RESOLVED) :=
  (claimResolved_both_and_dex w ⟨hB, hInv, live⟩ h).2
/-! ## Opcode 13 -/

set_option hygiene false in
/-- Step `closeSingleLegSide` on one side, given that side's typed setters `setOi`, `setRaw` and the readback
    lemma `readAdl` of its ADL field. -/
local macro "close_side " setOi:ident setRaw:ident readAdl:ident : tactic => `(tactic| (
  unfold closeSingleLegSide at h
  iterate 2 ctx_peel_step h
  cases wd
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  case' false =>
    obtain ⟨cap, s1, hk, h⟩ := (bind_ok_iff ..).mp h
    have st1 := (legCloseCap_spec (hSp.mono (by decide)) hk).2
    have c := c.stackOnly f st1.2.1
    iterate 2 ctx_peel_step h
    have stk := st1.1
  case' true =>
    ctx_peel_step h
    repeat' split at h
  any_goals
    obtain ⟨red, s1, hk, h⟩ := (bind_ok_iff ..).mp h
    have st1 : StepOK s s1 8 := by first
      | exact (mulDiv64_step (hSp.mono (by decide)) hk).2.2
      | exact ((pure_ok_iff ..).mp hk).2 ▸ .refl _ _
    have c := c.stackOnly f st1.2.1
    ctx_peel_step h
    change ($setOi m _ >>= _) s1 = _ at h
    ctx_peel_step h
    have stk := StackStep.of_sp st1.1 (storeU64_sp hk)
  all_goals
    change ($setRaw m _ >>= _) _ = _ at h
    ctx_peel_step h
    have room := StackRoom.of_sp_eq (MathSpecs.StackStep.room_after hSp stk) (storeU64_sp hk)
    obtain ⟨adl, s3, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, le, st3⟩ := deriveAdlU64_spec room hk
    have c := c.stackOnly f st3.2.1
    obtain ⟨r, w⟩ := $readAdl _ _ _ _ f.vm h
    rw [c.rm] at r
    have c := c.wM f (by decide) (by decide) r w
    have le := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le)
    exact ⟨_, c, fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨by first | exact le | exact a1, by first | exact le | exact a2, a3,
      a4, a5, a6⟩, rfl, fun _ => rfl, .inl rfl, .ofEq rfl, ⟨0, fun _ => rfl, by simp [minU_zero_left],
      by simp [minU_zero_left]⟩, .refl _⟩))

/-- **`closeSingleLegSide`, long side**: only `oiLong`, `rawBasisLong` and `adlLong` change, the stored ADL index is
    at most `ADL_ONE`, and the market relation `MktRel` holds with dex, header and leg untouched. -/
theorem closeLong_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8))
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd s = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  close_side Market.set_oiLong Market.set_rawBasisLong Market.read_after_set_adlLong
/-- **`closeSingleLegSide`, short side**: the same statement for `oiShort`, `rawBasisShort` and `adlShort`. -/
theorem closeShort_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8))
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd s = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  close_side Market.set_oiShort Market.set_rawBasisShort Market.read_after_set_adlShort

/-- Either side of `closeSingleLegSide`, selected by its three offsets. -/
theorem close_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {oiOff rawOff adlOff rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8)) (h : closeSingleLegSide m oiOff rawOff adlOff rawB wd s = .ok () s')
    (side : (oiOff, rawOff, adlOff) = (Market.oiLongOff, Market.rawBasisLongOff, Market.adlLongOff) ∨
      (oiOff, rawOff, adlOff) = (Market.oiShortOff, Market.rawBasisShortOff, Market.adlShortOff)) :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  rcases side with e | e
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  · exact closeLong_rel f c hSp h
  · exact closeShort_rel f c hSp h

private theorem clearDeadLeg_both_and_auth (w : TypedWorld) {ch metas signers ix hCpi sPost}
    (ctx : CoreTxCtx w ch metas signers ix)
    (h : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi ch metas signers ix w.progId hCpi) = .ok () sPost) :
    StepBoth (DexBucketsRel (opDexOk ix .clearDeadLeg)) InsRel w (opKept ix .clearDeadLeg) .clearDeadLeg ch
      (commitTx ch metas signers sPost) ∧ DmpAuth w ch metas (· ≠ STATUS_RESOLVED) := by
  change handleClearDeadLeg _ _ = _ at h
  have hDef : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi ch metas signers ix w.progId hCpi) =
      (do
        let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack ACC_MEM_LO
        (ta_priv% checkDexMarketPortfolio) dex mkt pfl progId
        let dData := AccountView.dataPtr dex
        let mData := AccountView.dataPtr mkt
        let fData := AccountView.dataPtr pfl
        Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
        PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
        let st ← Market.get_status mData
        SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
        let curSlot ← Percolator.Core.Kernels.getClockSlot
        let mid ← Market.get_marketId mData
        let slotIdx ← findLegLoop fData mid 0
        SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
        let lp := legPtrAt fData slotIdx
        Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
        let side ← Leg.get_side lp
        let rawB ← Leg.get_rawBasis lp
        SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
        let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
        if sf > 0 then
          let n ← LeanSVM.Input.numAccounts ACC_MEM_LO
          let mktArr ← stackAlloc 8
          storeU64 mktArr 0 mkt
          let tc := if n > 3 then n - 3 else 0
          let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
          let freshCtx ← stackAlloc 40
          storeU64 freshCtx 0 progId
          storeU64 freshCtx 8 mktArr
          storeU64 freshCtx 16 1
          storeU64 freshCtx 24 ts
          storeU64 freshCtx 32 tc
          checkAllLegsFreshLoop fData freshCtx curSlot 0 false
        Percolator.Core.Impl.clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64)
          ⟨LeanSVM.Verify.DslEvent.slot2 mkt pfl, ix, progId⟩
        syncLegMargins mData fData slotIdx curSlot
        freeLegIfEmpty fData slotIdx) (serializeTxWithCpi ch metas signers ix w.progId hCpi) := rfl
  rw [hDef] at h
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at h
  obtain ⟨b, I, h⟩ := dmpEntry_full ctx h
  have E := I.entry
  have pf := E.frame
  svm_symexec h
  peel h with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := E.still.trans_same (cf.to_memStackOr (Nat.le_refl _))
  svm_symexec h 3 using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have f : Frame (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
    (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) := pf.leg hi
  have c := (Ctx.init (s := b.sPre) (d := AccountView.dataPtr (b.slotPtr 0)) (m := AccountView.dataPtr (b.slotPtr 1))
    (p := AccountView.dataPtr (b.slotPtr 2)) (lp := legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).stackOnly
      f clock
  generalize hD : Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) = D0 at c
  generalize hM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) = M0 at c
  generalize hH : PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) = H0 at c
  generalize hL : Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) = L0 at c
  have act : L0.active ≠ 0 := c.rl ▸ FirstRes.active hfindLegLoop_1 hreq_1
  have live0 : M0.status ≠ STATUS_RESOLVED := fun e => by
    have hr : Market.read clockPost (AccountView.dataPtr (b.slotPtr 1)) =
        Market.read (b.sPreCpi hCpi) (AccountView.dataPtr (b.slotPtr 1)) :=
      (Market.read_eq_of_memStackOr pf.vm clock (fun _ _ h => h)).trans
        (Market.read_eq_of_memStackOr pf.vm E.still (fun _ _ h => h)).symm
    rcases ((c.rm ▸ hr.symm) ▸ hreq : M0.status = STATUS_ACTIVE ∨ M0.status = STATUS_WINDDOWN) with h1 | h1
    · exact absurd (e ▸ h1) (by decide)
    · exact absurd (e ▸ h1) (by decide)
  have hAuth := I.auth (stOk := (· ≠ STATUS_RESOLVED)) (hM ▸ live0)
  dsimp only at h
  ctx_peel h
  obtain ⟨sf, settled, hSettle, h⟩ := (bind_ok_iff ..).mp h
  have hi8 : STACK_MEM_HI.toNat - 40 ≤ clockPost.stackSp.toNat := cs.1
  obtain ⟨s1, s2⟩ := (settleAndRefreshLeg_foot hreq_1
    (Nat.le_trans (show 96 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1) hSettle).2
  obtain ⟨D1, M1, H1, L1, c, dm, hp, i3, bal⟩ := settle_dm (ok := opDexOk ix .clearDeadLeg) pf hi c act
    ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩ hSettle
    (bad := false) (buf := false) nofun (.inl live0) (.inl rfl) (.inr (.inl rfl)) fun _ => .inr (.inr rfl)
  have hMeta1 := ClearDeadLegFwdSpec.settle_keeps_leg_meta pf hi
    (c := (Ctx.init (s := b.sPre) (d := AccountView.dataPtr (b.slotPtr 0)) (m := AccountView.dataPtr (b.slotPtr 1))
      (p := AccountView.dataPtr (b.slotPtr 2)) (lp := legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).stackOnly
      f clock)
    ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩
    (fun _ _ _ _ _ hk => UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot hk).2.2
      (settleFirewallLoss_foot hk).2.1))
    (fun _ _ _ _ hr hk => (realizeWinnerPnl_foot hr.1 hk).2)
    hSettle
  have hM1Mid : M1.marketId = M0.marketId := congrArg (fun x => x.2.2.1.2.marketId) dm.mkt
  have hMid0 : clockPost.readU64 (AccountView.dataPtr (b.slotPtr 1) + Market.marketIdOff) = M0.marketId :=
    congrArg Market.marketId ((Ctx.init.stackOnly f clock).rm.trans (by rw [hM]))
  have hFirst0 : ∀ j : UInt64, j.toNat < slotIdx.toNat →
      ¬ LegMatch b.sPre (AccountView.dataPtr (b.slotPtr 2)) M0.marketId j := by
    intro j hj hm
    rcases hfindLegLoop_1 with ⟨_, _, _, hBef⟩ | ⟨hEq, _⟩
    · have hClkEq : Leg.read clockPost (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) j) =
          Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) j) :=
        Leg.read_eq_of_memStackOr (pf.leg (by omega)).vl clock (fun _ _ hf => hf)
      exact hBef j (Nat.zero_le _) hj (by
        dsimp only [LegMatch]
        rw [hClkEq, hMid0]
        exact hm)
    · rw [hEq] at hi
      exact absurd hi (by decide)
  have hL0Mid : L0.marketId = M0.marketId := by
    rcases hfindLegLoop_1 with ⟨_, _, hHit, _⟩ | ⟨hEq, _⟩
    · have hLClk : Leg.read clockPost (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) = L0 := by
        rw [(Ctx.init.stackOnly f clock).rl, hL]
      exact (congrArg Leg.marketId hLClk).symm.trans (hHit.2.trans hMid0)
    · rw [hEq] at hi
      exact absurd hi (by decide)
  have hL1Mid : L1.marketId = M1.marketId := by
    rw [← c.rl, hMeta1.2.1, hL, hL0Mid, hM1Mid]
  have big : 1000 ≤ STACK_MEM_HI.toNat := by decide
  have s3 : clockPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := cs.2
  have up : settled.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hTail : ∀ {st : UInt8} {sPreC : SvmState},
      Ctx b.sPre sPreC (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
        (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) D1 M1 H1 L1 →
      StackRoom sPreC 64 →
      (do
        Percolator.Core.Impl.clearDeadLegCloseHandler.run (SolanaM.pure st.toUInt64)
          ⟨LeanSVM.Verify.DslEvent.slot2 (b.slotPtr 1) (b.slotPtr 2), TxBuilderAuto.ixSlice b, b.progIdPtr⟩
        syncLegMargins (AccountView.dataPtr (b.slotPtr 1)) (AccountView.dataPtr (b.slotPtr 2)) slotIdx slot
        freeLegIfEmpty (AccountView.dataPtr (b.slotPtr 2)) slotIdx) sPreC = .ok () sPost →
      StepBoth (DexBucketsRel (opDexOk ix .clearDeadLeg)) InsRel w (opKept ix .clearDeadLeg) .clearDeadLeg ch
        (commitTx ch metas signers sPost) ∧ DmpAuth w ch metas (· ≠ STATUS_RESOLVED) := by
    intro st sPreC cC hRoomC hC
    obtain ⟨_, sMid, hClose, hC⟩ := (bind_ok_iff ..).mp hC
    have hFindC := ClearDeadLegDslSpec.findLegLoop_of_ctx pf hi cC (i3 ▸ act) hL1Mid
      (fun j hj => hM1Mid ▸ hFirst0 j hj)
    obtain ⟨oi', r', adl', _, _, _, _, _, hAdlNat, hStep16, cClose⟩ :=
      ClearDeadLegDslSpec.clearDeadLegClose_ctx hClose hi hFindC f cC (hRoomC.mono (by decide))
    have hAdlLe : adl' ≤ ADL_ONE := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [hAdlNat]
      split
      · exact Nat.le_refl _
      · rename_i hN
        have hLt : oi'.toNat < r'.toNat := Nat.lt_of_not_le fun hLe =>
          hN (.inr (UInt64.le_iff_toNat_le.mpr hLe))
        exact Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hLt))
          (Nat.le_of_eq (Nat.mul_comm _ _)))
    have relC : MktRel D1 D1 M1 (if decide (L1.side = SIDE_LONG) = true then
        { M1 with oiLong := oi', rawBasisLong := r', adlLong := adl', activeLegs := M1.activeLegs - 1 }
      else
        { M1 with oiShort := oi', rawBasisShort := r', adlShort := adl', activeLegs := M1.activeLegs - 1 }) := by
      split
      all_goals
        refine ⟨fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨?_, ?_, a3, a4, a5, a6⟩, rfl, fun _ => rfl, .inl rfl, .ofEq rfl,
          ⟨0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, .refl _⟩
        all_goals first | exact hAdlLe | exact a1 | exact a2
    obtain ⟨_, s9, hSync, hFree⟩ := (bind_ok_iff ..).mp hC
    have roomSync : StackRoom sMid 40 := (MathSpecs.StackStep.room_after hRoomC hStep16).mono (by decide)
    obtain ⟨newMm, newIm, hNm, hNi, c2, lf, hMt, hIt, -⟩ := syncLegMargins_spec pf hi slot _ _
      cClose.rd cClose.rm cClose.rh cClose.rl roomSync hSync
    have cK := cClose.trans c2
    subst hD hM hH hL
    refine ⟨E.finish (fun _ => .refl) hi cK (dm.trans (DM.ofRel relC rfl rfl (absurd · (by decide))
      fun _ hk => hk.imp_right (·.imp_right And.left))) hp ⟨?_, ?_, ?_, ?_⟩
      hFree Ctx.init .refl id (.inl live0), hAuth⟩
    · intro hle
      have moved := bal.1 hle
      have lkf := lf.2
      simp only [TxSlotBundle.dataPtr, legVal, i3, act, ↓reduceIte] at moved lkf hle ⊢
      omega
    · intro hle
      have moved := bal.2.1 hle
      dsimp only at hMt ⊢
      simp only [TxSlotBundle.dataPtr, legVal, i3, act, ↓reduceIte] at moved hle hMt ⊢
      have hm2 := hMt (by omega)
      omega
    · intro hle
      have moved := bal.2.2.1 hle
      dsimp only at hIt ⊢
      simp only [TxSlotBundle.dataPtr, legVal, i3, act, ↓reduceIte] at moved hle hIt ⊢
      have hi2 := hIt (by omega)
      omega
    · exact fun _ _ => syncFlatZero rfl hNm hNi
  split at h
  · svm_symexec +split h
    all_goals
      have b2 : freshCtx.toNat + 40 ≤ settled.stackSp.toNat := by svm_frame_arith
      obtain ⟨_, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨t1, t2⟩ := hstack
      obtain ⟨lf, t3, t4⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by omega) hLoop
      have c := c.stackOnly f (((hframe.weaken_below (V := fun _ => False) (by
        foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx])).to_memStackOr (by omega)).trans_same
        (lf.to_memStackOr (by omega)))
      exact hTail c ⟨by omega, by omega⟩ h
  · exact hTail c ⟨by omega, up⟩ h
/-- **Opcode 13.** The compiled `handleClearDeadLeg` preserves the invariant, the frozen fields and the vault
    ledger inequalities: settle, the optional all-legs freshness check (stack only), the side close, the leg
    flattening, `syncLegMargins` and `freeLegIfEmpty`. Every market keeps `opKept` and steps by `InsRel`. -/
theorem clearDeadLeg_both (w : TypedWorld) : HandlerBoth InsRel w .clearDeadLeg :=
  fun _ _ _ _ _ _ hB hInv _ _ _ h scope =>
    (clearDeadLeg_both_and_auth w ⟨hB, hInv, scope.funds.existing⟩ h).1
/-- Compiled `handleClearDeadLeg` (`Op 13`) enforces `DmpAuth w c ms (· ≠ STATUS_RESOLVED)`. -/
theorem clearDeadLeg_auth_spec (w : TypedWorld) {c metas signers ix hCpi sPost}
    (hB : AgaveTxBounds c metas signers ix) (hInv : w.Inv c)
    (live : ExitViewAuto.ExistingFunded c metas)
    (h : handleClearDeadLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DmpAuth w c metas (· ≠ STATUS_RESOLVED) :=
  (clearDeadLeg_both_and_auth w ⟨hB, hInv, live⟩ h).2
end PromiseCoreWaveHandlersTrade
end Percolator.Verify
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTrade."
