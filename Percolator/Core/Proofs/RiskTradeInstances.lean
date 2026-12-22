import Percolator.Core.Audit.Risk
import Percolator.Core.Proofs.TradeOps
import Percolator.Verify.RiskArith
import Percolator.Verify.RiskTradeArith
import Percolator.Verify.PromiseCoreTradeFwd
import Percolator.Audit.ExitStepShort
import Percolator.Audit.ExitStepInstances

/-!
# Percolator.Core.Proofs.RiskTradeInstances

B4 `RiskGatedLegOp` instance for Core Op 11 (`IxOp.trade`, `TradeNoCpi`), mode `1` (bilateral
reduce), over `coreDispatch .classic` (`percolator-lean#332`).

Read the scope before citing it:
- **Restricted domain** `op11ReducePre`. The equivalence says nothing about rejections outside it.
- **No health, freshness or margin condition appears in the gate.** `Fresh` is `True`, `Gate`
  is `0 < qty ∧ execPrice ≤ MAX_PRICE` and ignores `HealthNotion`. The off-mark spread payer's
  IM check is assumed inside the domain (`PayerOk`), not characterised as a rejection.
- Not covered: modes `0`, `2`, `3`, `4`; partial close by an off-mark spread payer; the
  same-owner self-trade (`ownerS = dupOf ownerL`); trailing accounts; Op 23.

The reject clauses (`DupViolates`, fewer than 6 accounts) need no domain hypothesis.
-/

set_option autoImplicit false

namespace Percolator.Core.Proofs.RiskTrade

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ExitViewAuto (Funded)
open Percolator Percolator.Core Percolator.Core.Impl Percolator.Core.Audit
open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Audit
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.PromiseCoreWindDownCranksFwd (wk witPolicy)
open Percolator.Verify.TypedChainComposition
open Percolator.Core.Proofs.TradeHelpers
open Percolator.Verify.TypedTradeDslBridge (handleTradeDsl_ok_imp_old)

/-! ### 1. Dispatch plumbing and parser rejection arms -/

private theorem coreOk_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    (coreDispatch .classic).ok c pid ms sg ix = coreOk c pid ms sg ix := by
  unfold ProgramDispatch.ok ProgramDispatch.exec coreDispatch TokenFlavor.handler coreOk
  rw [serializeTxWithCpi_default]

private theorem run_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} :
    (coreDispatch .classic).run c pid ms sg ix = runCore c pid ms sg ix := by
  unfold ProgramDispatch.run ProgramDispatch.exec coreDispatch TokenFlavor.handler runCore
    executeChainTxn
  rw [serializeTxWithCpi_default]
  cases Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) <;> rfl

private theorem run_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (h : coreOk c pid ms sg ix = false) :
    (runCore c pid ms sg ix).accts = c.accts := by
  unfold coreOk Contract.succeeded at h
  unfold runCore executeChainTxn
  dsimp only
  cases hD : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | err _ _ => rfl
  | ok _ _ => rw [hD] at h; cases h

/-- A passing Op 11 has at least six accounts and satisfies the `ownerS = dupOf ownerL` roles. -/
private theorem op11_roles_of_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.trade) (hOk : coreOk c pid ms sg ix = true) :
    6 ≤ ms.length ∧ ¬ DupViolates trade6Roles ms := by
  obtain ⟨sPost, hRun⟩ := coreOk_true_iff.mp hOk
  have hH : handleTrade ACC_MEM_LO (serializeTx c ms sg ix pid) = .ok () sPost := by
    have hR := dispatch_route_op_cpi (pid := pid) (hCpi := defaultCpiHandler) hB hPos
    rw [hOp] at hR
    exact handleTradeDsl_ok_imp_old hB rfl (hR.symm.trans hRun)
  obtain ⟨b, _, _, hCanon, _⟩ :=
    Percolator.Verify.AbstractTradeAndLiqSpecs.handleTrade_spec hB hH
  have hLen : 6 ≤ ms.length := b.tx.hLen
  refine ⟨hLen, ?_⟩
  rintro ⟨_, i, j, hij, hKey, hRole⟩
  have nd : ∀ k : Fin 6, k.val < 5 → b.tx.nonDup k = true := by
    intro k hk
    rcases k with ⟨_ | _ | _ | _ | _ | n, hn⟩
    · exact b.dex_nonDup
    · exact b.mkt_nonDup
    · exact b.pflL_nonDup
    · exact b.ownerL_nonDup
    · exact b.pflS_nonDup
    · change n + 5 < 5 at hk
      omega
  have ne : ∀ a d : Fin 6, a.val < d.val → b.tx.nonDup a = true → b.tx.nonDup d = true →
      (ms[a.val]'(Nat.lt_of_lt_of_le a.isLt hLen)).key ≠
        (ms[d.val]'(Nat.lt_of_lt_of_le d.isLt hLen)).key := by
    intro a d had ha hd
    have hl := txAccSpecs_length c ms sg
    exact txAccSpecs_nonDup_key_ne c ms sg (i := a.val) (j := d.val)
      (by omega) (by omega) (Nat.ne_of_lt had)
      (b.tx.hNonDup a ha) (b.tx.hNonDup d hd)
  by_cases hj : j.val < 5
  · exact ne i j hij (nd i (by omega)) (nd j hj) hKey
  · have hj5 : j = 5 := by
      apply Fin.ext
      have := j.isLt
      change j.val = 5
      omega
    subst hj5
    obtain ⟨hp, hPrev⟩ := hRole
    have hi : i.val < 5 := hij
    rcases hCanon with h5 | h3
    · have hnd5 : b.tx.nonDup 5 = true := by
        have h := b.ownerS_canon_nonDup
        rwa [show b.ownerSCanon = 5 from Fin.ext h5] at h
      exact ne i 5 hij (nd i hi) hnd5 hKey
    · have hk := b.ownerS_canon_key
      rw [show b.ownerSCanon = 3 from Fin.ext h3] at hk
      exact hPrev hk

private theorem op11_reject_dup {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hB : AgaveTxBounds c ms sg ix) (hPos : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = IxOp.trade)
    (hBad : DupViolates trade6Roles ms ∨ ms.length < 6) :
    (coreDispatch .classic).ok c pid ms sg ix = false ∧
    ((coreDispatch .classic).run c pid ms sg ix).accts = c.accts := by
  have h : coreOk c pid ms sg ix = false := by
    cases hOk : coreOk c pid ms sg ix with
    | false => rfl
    | true =>
      obtain ⟨hLen, hNo⟩ := op11_roles_of_ok hB hPos hOp hOk
      exact hBad.elim (fun d => absurd d hNo) (fun s => by omega)
  exact ⟨coreOk_eq.trans h, run_eq ▸ run_of_not_ok h⟩

/-! ### 2. The restricted instance -/

/-- Signatures of both owners and the DEX / owner linkage of the market and portfolios. -/
def op11Auth (x : Query.Inputs (Fin 6)) (_s : Scope) (_c : Chain) : Prop :=
  x.signer 3 = true ∧ x.signer 5 = true ∧
  (Market.readBytes (x.acct 1).data).dex = x.key 0 ∧
  (PortfolioHeader.readBytes (x.acct 2).data).dex = x.key 0 ∧
  (PortfolioHeader.readBytes (x.acct 4).data).dex = x.key 0 ∧
  (PortfolioHeader.readBytes (x.acct 2).data).owner = x.key 3 ∧
  (PortfolioHeader.readBytes (x.acct 4).data).owner = x.key 5

/-- Input gate only: positive quantity and bounded execution price. Carries no health or margin
    condition and ignores `HealthNotion`. -/
def op11Gate (_h : HealthNotion) (x : Query.Inputs (Fin 6)) (_s : Scope) (_c : Chain) : Prop :=
  0 < byteArrayReadU64 x.ix 2 ∧ byteArrayReadU64 x.ix 10 ≤ MAX_PRICE

/-- Leg record in slot `j` of a portfolio account. -/
abbrev op11Leg (a : ChainAcct) (j : UInt64) : Leg := wL a j.toNat

/-- Restricted domain of the Op 11 mode-1 instance. None of these is characterised as a
    runtime rejection.

    The trade-state half (`ReduceHyps`) is stated on the serialized input image
    (`∀ S : LocalTxSetup …`, reading `S.slots.sPre`), not on account bytes. Program ownership,
    sizes, magics, market status and `qty ≤ rawBasis` sit here because this file has no backward
    theorem that derives them from success.

    Static setup: exactly the six `tradeMetas` accounts with pairwise distinct keys, size bounds,
    an 18-byte instruction, funded writable accounts, program ownership, exact sizes and magics.

    Trade state (`ReduceHyps`, assumed whenever the gate holds): both legs are the first match of
    the market, long/short and settled, unreduced sides (no ADL), `qty ≤ rawBasis` on each side,
    no-wrap bounds, the spread is funded from the payer's free capital, and off the mark the
    payer closes its leg in full and passes its IM inequality (`PayerOk`). -/
def op11ReducePre (x : Query.Inputs (Fin 6)) (s : Scope) (c : Chain) : Prop :=
  s.metas = Percolator.Verify.PromiseCoreKernelFwd.tradeMetas (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5) ∧
  (s.metas.map TxAccMeta.key).Nodup ∧
  (∀ m ∈ s.metas, (c.acctOrEmpty m.key).data.size ≤ MAX_PERMITTED_DATA_LENGTH) ∧
  x.ix.size = 18 ∧ Funded c s.metas ∧
  ((x.acct 0).owner = s.program ∧ (x.acct 1).owner = s.program ∧
    (x.acct 2).owner = s.program ∧ (x.acct 4).owner = s.program) ∧
  ((x.acct 0).data.size = Dex.size.toNat ∧ (x.acct 1).data.size = Market.size.toNat ∧
    (x.acct 2).data.size = PflOff.size.toNat ∧ (x.acct 4).data.size = PflOff.size.toNat) ∧
  ((Dex.readBytes (x.acct 0).data).magic = MAGIC_DEX ∧
    (Market.readBytes (x.acct 1).data).magic = MAGIC_MARKET ∧
    (PortfolioHeader.readBytes (x.acct 2).data).magic = MAGIC_PORTFOLIO ∧
    (PortfolioHeader.readBytes (x.acct 4).data).magic = MAGIC_PORTFOLIO) ∧
  ∃ iL iS : UInt64, iL.toNat < 8 ∧ iS.toNat < 8 ∧
    (0 < byteArrayReadU64 x.ix 2 → byteArrayReadU64 x.ix 10 ≤ MAX_PRICE →
      ∀ S : LocalTxSetup c s.metas s.signers x.ix s.program,
        ReduceHyps (AccountView.dataPtr (S.slots.slotPtr 2))
          (AccountView.dataPtr (S.slots.slotPtr 4)) iL iS (AccountView.keyPtr (S.slots.slotPtr 1))
          S.slots.sPre c.slot (Market.readBytes (x.acct 1).data)
          (PortfolioHeader.readBytes (x.acct 2).data) (op11Leg (x.acct 2) iL)
          (PortfolioHeader.readBytes (x.acct 4).data) (op11Leg (x.acct 4) iS)
          (byteArrayReadU64 x.ix 2) (byteArrayReadU64 x.ix 10))

/-- Committed effect of a passing mode-1 trade: exact books, non-interference outside the four
    state accounts, both open interests lowered by exactly `qty` (strictly), both matched legs
    `LegStrictlyReduces`, and, off the mark, the spread payer's committed header satisfies
    `PortfolioHeaderImOk`. That IM clause follows from the assumed `PayerOk`, not from a program
    rejection. -/
def op11ReducePost (x : Query.Inputs (Fin 6)) (_s : Scope) (c : Chain)
    (accts' : Pubkey → Option ChainAcct) : Prop :=
  let qty := byteArrayReadU64 x.ix 2
  let px := byteArrayReadU64 x.ix 10
  let M := Market.readBytes (x.acct 1).data
  ∃ d' m' pL' pS',
    accts' (x.key 0) = some d' ∧ accts' (x.key 1) = some m' ∧
    accts' (x.key 2) = some pL' ∧ accts' (x.key 4) = some pS' ∧
    dexMktBookOk (Dex.readBytes (x.acct 0).data) (Dex.readBytes d'.data) M
      (Market.readBytes m'.data) ∧
    pflBookOk (x.acct 2).data pL'.data ∧ pflBookOk (x.acct 4).data pS'.data ∧
    (∀ k, k ≠ x.key 0 → k ≠ x.key 1 → k ≠ x.key 2 → k ≠ x.key 4 → accts' k = c.accts k) ∧
    (Market.readBytes m'.data).oiLong.toNat + qty.toNat = M.oiLong.toNat ∧
    (Market.readBytes m'.data).oiShort.toNat + qty.toNat = M.oiShort.toNat ∧
    (Market.readBytes m'.data).oiLong.toNat < M.oiLong.toNat ∧
    (Market.readBytes m'.data).oiShort.toNat < M.oiShort.toNat ∧
    (px ≠ 0 → px ≠ M.markPrice →
      PortfolioHeaderImOk
        (PortfolioHeader.readBytes (if px > M.markPrice then pS' else pL').data)) ∧
    ∃ iL iS : UInt64, iL.toNat < 8 ∧ iS.toNat < 8 ∧
      (op11Leg (x.acct 2) iL).market = x.key 1 ∧ (op11Leg (x.acct 4) iS).market = x.key 1 ∧
      LegStrictlyReduces (op11Leg (x.acct 2) iL) (wL pL' iL.toNat) ∧
      LegStrictlyReduces (op11Leg (x.acct 4) iS) (wL pS' iS.toNat)

private theorem payer_header_im {H : PortfolioHeader} {sp : Nat} (hlt : sp < 2 ^ 64)
    (hle : sp ≤ H.capital.toNat)
    (him : H.totalIm.toNat + sp ≤ H.capital.toNat + H.totalLockedMm.toNat) :
    PortfolioHeaderImOk { H with capital := H.capital - UInt64.ofNat sp } := by
  have e : (UInt64.ofNat sp).toNat = sp := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  exact (Percolator.Verify.RiskArith.portfolioHeaderImOk_sub_capital_iff _ _ _ _
    (e.symm ▸ hle)).mpr (e.symm ▸ him)

/-- The committed leg written by the reduce (zeroed, or `redLeg`) strictly reduces the old one. -/
private theorem committed_leg_reduces {H : PortfolioHeader} {L L' : Leg} {M : Market}
    {cur qty : UInt64} (ha : L.active ≠ 0) (hs : L.side ≠ SIDE_FLAT) (hq : 0 < qty)
    (hle : qty ≤ L.rawBasis)
    (h : L' = if L.rawBasis = qty then zeroLeg else redLeg H L M cur qty) :
    LegStrictlyReduces L L' := by
  have q := UInt64.lt_iff_toNat_lt.mp hq
  have le := UInt64.le_iff_toNat_le.mp hle
  have q' : 0 < qty.toNat := q
  refine ⟨ha, hs, UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q le), ?_⟩
  by_cases full : L.rawBasis = qty
  · rw [h, ite_eq_left full]
    exact .inl ⟨rfl, .inl rfl⟩
  · rw [h, ite_eq_right full]
    have f := redLeg_facts H L M cur qty
    have side : (redLeg H L M cur qty).side = L.side := by
      have e : (refLeg H L M cur).rawBasis ≠ qty := full
      unfold redLeg debitLeg
      rw [ite_eq_right e]
      rfl
    refine .inr ⟨f.1.symm ▸ ha, side, UInt64.lt_iff_toNat_lt.mpr ?_⟩
    rw [f.2.2.1]
    exact Percolator.Verify.RiskTradeArith.debited_basis_lt L qty le q'

/-- Forward direction: on the domain, signatures, linkage and the input gate make compiled
    `Core.dispatch` succeed with `op11ReducePost`. -/
private theorem op11_forward {c : Chain} {pid : Pubkey} {sg : List Pubkey} {ix : ByteArray}
    {dex mkt pL oL pS oS : Pubkey}
    (S : LocalTxSetup c (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix pid)
    (hOp : byteArrayRead ix 0 = IxOp.trade) (hMode : byteArrayRead ix 1 = 1) (hSz : ix.size = 18)
    (hPx : byteArrayReadU64 ix 10 ≤ MAX_PRICE)
    (funded : Funded c (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS))
    (sig : oL ∈ sg ∧ oS ∈ sg)
    (own : ∀ k ∈ [dex, mkt, pL, pS], (c.acctOrEmpty k).owner = pid)
    (size : (c.acctOrEmpty dex).data.size = Dex.size.toNat ∧
      (c.acctOrEmpty mkt).data.size = Market.size.toNat ∧
      (c.acctOrEmpty pL).data.size = PflOff.size.toNat ∧
      (c.acctOrEmpty pS).data.size = PflOff.size.toNat)
    (magic : (Dex.readBytes (c.acctOrEmpty dex).data).magic = MAGIC_DEX ∧
      (Market.readBytes (c.acctOrEmpty mkt).data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pL).data).magic = MAGIC_PORTFOLIO ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pS).data).magic = MAGIC_PORTFOLIO)
    (link : (Market.readBytes (c.acctOrEmpty mkt).data).dex = dex ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pL).data).dex = dex ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pS).data).dex = dex ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pL).data).owner = oL ∧
      (PortfolioHeader.readBytes (c.acctOrEmpty pS).data).owner = oS)
    {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8)
    (h : ReduceHyps (AccountView.dataPtr (S.slots.slotPtr 2))
      (AccountView.dataPtr (S.slots.slotPtr 4)) iL iS (AccountView.keyPtr (S.slots.slotPtr 1))
      S.slots.sPre c.slot (Market.readBytes (c.acctOrEmpty mkt).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty pL).data) (op11Leg (c.acctOrEmpty pL) iL)
      (PortfolioHeader.readBytes (c.acctOrEmpty pS).data) (op11Leg (c.acctOrEmpty pS) iS)
      (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10)) :
    coreOk c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix = true ∧
    ∃ m' pL' pS',
      (runCore c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix).accts mkt = some m' ∧
      (runCore c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix).accts pL = some pL' ∧
      (runCore c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix).accts pS = some pS' ∧
      Market.readBytes m'.data = bilatMkt (Market.readBytes (c.acctOrEmpty mkt).data)
        (op11Leg (c.acctOrEmpty pL) iL) (op11Leg (c.acctOrEmpty pS) iS)
        (byteArrayReadU64 ix 2) ∧
      (byteArrayReadU64 ix 10 ≠ 0 →
        byteArrayReadU64 ix 10 ≠ (Market.readBytes (c.acctOrEmpty mkt).data).markPrice →
        PortfolioHeaderImOk (PortfolioHeader.readBytes
          (if byteArrayReadU64 ix 10 > (Market.readBytes (c.acctOrEmpty mkt).data).markPrice
            then pS' else pL').data)) ∧
      ((op11Leg (c.acctOrEmpty pL) iL).market = mkt ∧
        (op11Leg (c.acctOrEmpty pS) iS).market = mkt ∧
        LegStrictlyReduces (op11Leg (c.acctOrEmpty pL) iL) (wL pL' iL.toNat) ∧
        LegStrictlyReduces (op11Leg (c.acctOrEmpty pS) iS) (wL pS' iS.toNat)) := by
  have z0 := Nat.le_of_eq size.1.symm
  have z1 := Nat.le_of_eq size.2.1.symm
  have z2 := Nat.le_of_eq size.2.2.1.symm
  have z4 := Nat.le_of_eq size.2.2.2.symm
  have hz2 : PortfolioHeader.size.toNat ≤ (c.acctOrEmpty pL).data.size :=
    Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) z2
  have hz4 : PortfolioHeader.size.toNat ≤ (c.acctOrEmpty pS).data.size :=
    Nat.le_trans (by decide : PortfolioHeader.size.toNat ≤ PflOff.size.toNat) z4
  have rD : Dex.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 0)) =
      Dex.readBytes (c.acctOrEmpty dex).data := by
    have e := S.acct_eq ⟨0, show 0 < 6 by decide⟩ dex
    have h := (S.facts 0 (show _ < 6 by decide)).readStruct (svm_codec Dex) (by rw [e]; exact z0)
    rw [e] at h
    exact h
  have rM : Market.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1)) =
      Market.readBytes (c.acctOrEmpty mkt).data := by
    have e := S.acct_eq ⟨1, show _ < 6 by decide⟩ mkt
    have h := (S.facts 1 (show _ < 6 by decide)).readStruct (svm_codec Market) (by rw [e]; exact z1)
    rw [e] at h
    exact h
  have rL : PortfolioHeader.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 2)) =
      PortfolioHeader.readBytes (c.acctOrEmpty pL).data := by
    have e := S.acct_eq ⟨2, show _ < 6 by decide⟩ pL
    have h := (S.facts 2 (show _ < 6 by decide)).readStruct (svm_codec PortfolioHeader) (by rw [e]; exact hz2)
    rw [e] at h
    exact h
  have rS : PortfolioHeader.read S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 4)) =
      PortfolioHeader.readBytes (c.acctOrEmpty pS).data := by
    have e := S.acct_eq ⟨4, show _ < 6 by decide⟩ pS
    have h := (S.facts 4 (show _ < 6 by decide)).readStruct (svm_codec PortfolioHeader) (by rw [e]; exact hz4)
    rw [e] at h
    exact h
  have w : TradeWire S (Dex.readBytes (c.acctOrEmpty dex).data)
      (Market.readBytes (c.acctOrEmpty mkt).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty pL).data)
      (PortfolioHeader.readBytes (c.acctOrEmpty pS).data) :=
    ⟨⟨hSz, hMode, hPx⟩, sig, own, size, rD, rM, rL, rS,
      magic, link⟩
  have lgL : Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) iL) =
      op11Leg (c.acctOrEmpty pL) iL :=
    legLayout_ptr (S.slots.dataPtr 2) iL ▸
      S.readArray ⟨2, show _ < 6 by decide⟩ legLayout (svm_codec Leg)
        (Nat.le_trans (by decide : legLayout.totalSize ≤ PflOff.size.toNat) z2) (by decide) hiL
  have lgS : Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 4)) iS) =
      op11Leg (c.acctOrEmpty pS) iS :=
    legLayout_ptr (S.slots.dataPtr 4) iS ▸
      S.readArray ⟨4, show _ < 6 by decide⟩ legLayout (svm_codec Leg)
        (Nat.le_trans (by decide : legLayout.totalSize ≤ PflOff.size.toNat) z4) (by decide) hiS
  obtain ⟨t, m', p, found, read, red⟩ := core_dispatch_bilateral_reduce_close_exists
    (P := witPolicy) S (fun _ _ => ⟨trivial, id⟩) funded hOp hiL hiS w lgL lgS h
  have hrun : Percolator.Core.dispatch ACC_MEM_LO (serializeTx c
      (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix pid) =
      .ok () t := p.run
  have hOk : coreOk c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix = true := by
    unfold coreOk Contract.succeeded
    rw [hrun]
  have hRunEq : runCore c pid (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg ix =
      commitTx c (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas dex mkt pL oL pS oS) sg t := by
    unfold runCore executeChainTxn
    dsimp only
    rw [hrun]
  obtain ⟨pL', fL, rL⟩ := p.readStruct
    (S.metaWritable ⟨2, show _ < 6 by decide⟩ rfl) pL (svm_codec PortfolioHeader)
    (by have e := S.acct_eq ⟨2, show 2 < 6 by decide⟩ pL; show PortfolioHeader.size.toNat ≤ _; rw [e]; exact hz2)
  obtain ⟨pS', fS, rS⟩ := p.readStruct
    (S.metaWritable ⟨4, show _ < 6 by decide⟩ rfl) pS (svm_codec PortfolioHeader)
    (by have e := S.acct_eq ⟨4, show 4 < 6 by decide⟩ pS; show PortfolioHeader.size.toNat ≤ _; rw [e]; exact hz4)
  obtain ⟨_, _, hLegL, hLegS, hPflL, hPflS⟩ := red
  have cL : wL pL' iL.toNat =
      Leg.read t (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) iL) := by
    have e := S.acct_eq ⟨2, show 2 < 6 by decide⟩ pL
    obtain ⟨a, fa, ra⟩ := p.readArray (S.metaWritable ⟨2, show 2 < 6 by decide⟩ rfl) pL
      legLayout (svm_codec Leg) (by
        rw [e]; exact Nat.le_trans (by decide : legLayout.totalSize ≤ PflOff.size.toNat) z2)
      (by decide)
    obtain rfl := Option.some.inj (fa.symm.trans fL)
    exact (ra iL.toNat hiL).trans (congrArg (Leg.read t) (legLayout_ptr (S.slots.dataPtr 2) iL))
  have cS : wL pS' iS.toNat =
      Leg.read t (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 4)) iS) := by
    have e := S.acct_eq ⟨4, show 4 < 6 by decide⟩ pS
    obtain ⟨a, fa, ra⟩ := p.readArray (S.metaWritable ⟨4, show 4 < 6 by decide⟩ rfl) pS
      legLayout (svm_codec Leg) (by
        rw [e]; exact Nat.le_trans (by decide : legLayout.totalSize ≤ PflOff.size.toNat) z4)
      (by decide)
    obtain rfl := Option.some.inj (fa.symm.trans fS)
    exact (ra iS.toNat hiS).trans (congrArg (Leg.read t) (legLayout_ptr (S.slots.dataPtr 4) iS))
  have activeL : (op11Leg (c.acctOrEmpty pL) iL).active ≠ 0 := lgL ▸ h.hitL.1.1
  have activeS : (op11Leg (c.acctOrEmpty pS) iS).active ≠ 0 := lgS ▸ h.hitS.1.1
  have mktKey : readPubkey S.slots.sPre (AccountView.keyPtr (S.slots.slotPtr 1)) = mkt :=
    (S.facts 1 (show 1 < 6 by decide)).key
  have mL : (op11Leg (c.acctOrEmpty pL) iL).market = mkt := h.key.1.symm.trans mktKey
  have redL := committed_leg_reduces activeL (h.side.1 ▸ by decide) h.size.1 h.size.2.1
    (cL.trans hLegL)
  have redS := committed_leg_reduces activeS (h.side.2 ▸ by decide) h.size.1 h.size.2.2
    (cS.trans hLegS)
  refine ⟨hOk, m', pL', pS', hRunEq ▸ found, hRunEq ▸ fL, hRunEq ▸ fS, read,
    fun h0 hm => ?_, mL, h.key.2.trans mL, redL, redS⟩
  have gate := h.gate h0 hm
  have pay := h.pay
  by_cases dir : byteArrayReadU64 ix 10 > (Market.readBytes (c.acctOrEmpty mkt).data).markPrice
  · rw [ite_eq_left dir] at gate pay hPflS ⊢
    rw [show PortfolioHeader.readBytes pS'.data = _ from rS]
    exact Eq.mpr (congrArg PortfolioHeaderImOk hPflS) (payer_header_im h.spread pay.1 gate.2.1)
  · rw [ite_eq_right dir] at gate pay hPflL ⊢
    rw [show PortfolioHeader.readBytes pL'.data = _ from rL]
    exact Eq.mpr (congrArg PortfolioHeaderImOk hPflL) (payer_header_im h.spread pay.1 gate.2.1)

/-- **Core Op 11 (`TradeNoCpi`), mode 1 bilateral reduce**, as a `RiskGatedLegOp` instance over
    `coreDispatch .classic` (`Percolator.Core.dispatch`), for any `health : HealthNotion`.

    On `op11ReducePre`, success is decided by signatures, linkage, `0 < qty` and the price bound.
    The gate contains no health, freshness or margin condition (see the module note). The two
    rejection clauses (dup violations, short account list) hold without the domain. -/
theorem op11_reduce_riskGatedLegOp (health : HealthNotion) :
    RiskGatedLegOp (coreDispatch .classic) IxOp.trade (fun ix => byteArrayRead ix 1 = 1)
      trade6Roles health op11ReducePre op11Auth (fun _ _ _ => True) op11Gate
      none op11ReducePost := by
  refine ⟨?_, ?_, ?_⟩
  · intro c pid ms sg ix S hPos hOp hMode idx x s cond hPre
    obtain ⟨hMs, hNd, hSizes, hSz, hFunded, hOwn, hSize, hMagic, iL, iS, hiL, hiS, hHyps⟩ := hPre
    have hMs' : ms = Percolator.Verify.PromiseCoreKernelFwd.tradeMetas (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4) (x.key 5) := hMs
    have hLenEq : ms.length = 6 := by rw [hMs']; rfl
    have hSetup : LocalTxSetup c ms sg ix pid :=
      ⟨hSizes, by rw [hLenEq]; decide, by
        change ix.size = 18 at hSz
        rw [hSz]; decide, hNd⟩
    have hLive : Live c ms := by
      intro k hw a ha
      obtain ⟨m, hm, hmk⟩ := List.any_eq_true.mp hw
      have hk : m.key = k := by
        simp only [Bool.and_eq_true] at hmk
        exact eq_of_beq hmk.1
      obtain ⟨n, hn, hget⟩ := List.mem_iff_getElem.mp hm
      have hmk' : ms[n].key = k := hget ▸ hk
      have h := hFunded ⟨n, hn⟩ (show metaIsWritable ms ms[n].key = true from hmk' ▸ hw)
      change (c.acctOrEmpty ms[n].key).lamports ≠ 0 at h
      rw [hmk', AgaveAuto.acctOrEmpty_eq_of_lookup ha] at h
      exact h
    have hFwd : (op11Auth x s c ∧ True ∧ op11Gate health x s c ∧ SplPre none x c) →
        coreOk c pid ms sg ix = true ∧ op11ReducePost x s c (runCore c pid ms sg ix).accts := by
      rintro ⟨⟨s3, s5, l1, l2, l3, l4, l5⟩, -, ⟨hq, hpx⟩, -⟩
      have hS := hSetup
      rw [hMs'] at hS
      have hF : Funded c (Percolator.Verify.PromiseCoreKernelFwd.tradeMetas (x.key 0) (x.key 1) (x.key 2) (x.key 3) (x.key 4)
          (x.key 5)) := hMs' ▸ hFunded
      have hR := hHyps hq hpx (show LocalTxSetup c s.metas sg ix pid from hSetup)
      have hR' : ReduceHyps (AccountView.dataPtr (hS.slots.slotPtr 2))
          (AccountView.dataPtr (hS.slots.slotPtr 4)) iL iS
          (AccountView.keyPtr (hS.slots.slotPtr 1)) hS.slots.sPre c.slot
          (Market.readBytes (x.acct 1).data) (PortfolioHeader.readBytes (x.acct 2).data)
          (op11Leg (x.acct 2) iL) (PortfolioHeader.readBytes (x.acct 4).data)
          (op11Leg (x.acct 4) iS) (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10) := by
        have key : ∀ (ms₀ : List TxAccMeta) (e : ms = ms₀) (S₀ : LocalTxSetup c ms₀ sg ix pid),
            ReduceHyps (AccountView.dataPtr (hSetup.slots.slotPtr 2))
              (AccountView.dataPtr (hSetup.slots.slotPtr 4)) iL iS
              (AccountView.keyPtr (hSetup.slots.slotPtr 1)) hSetup.slots.sPre c.slot
              (Market.readBytes (x.acct 1).data) (PortfolioHeader.readBytes (x.acct 2).data)
              (op11Leg (x.acct 2) iL) (PortfolioHeader.readBytes (x.acct 4).data)
              (op11Leg (x.acct 4) iS) (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10) →
            ReduceHyps (AccountView.dataPtr (S₀.slots.slotPtr 2))
              (AccountView.dataPtr (S₀.slots.slotPtr 4)) iL iS
              (AccountView.keyPtr (S₀.slots.slotPtr 1)) S₀.slots.sPre c.slot
              (Market.readBytes (x.acct 1).data) (PortfolioHeader.readBytes (x.acct 2).data)
              (op11Leg (x.acct 2) iL) (PortfolioHeader.readBytes (x.acct 4).data)
              (op11Leg (x.acct 4) iS) (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10) := by
          intro ms₀ e
          subst e
          exact fun _ h => h
        exact key _ hMs' hS hR
      obtain ⟨hOk, m', pL', pS', fm, fL, fS, hm', hIm, hLegs⟩ :=
        op11_forward hS hOp hMode hSz hpx hF
          ⟨of_decide_eq_true s3, of_decide_eq_true s5⟩
          (fun k hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl
            · exact hOwn.1
            · exact hOwn.2.1
            · exact hOwn.2.2.1
            · exact hOwn.2.2.2)
          hSize hMagic ⟨l1, l2, l3, l4, l5⟩ hiL hiS hR'
      rw [← hMs'] at hOk fm fL fS
      refine ⟨hOk, ?_⟩
      obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerS, rest, d', m2, pL2, pS2, hL, _, _, _, _, _,
        _, _, _, _, _, _, _, fd, fm2, fL2, fS2, book, bL, bS, _, frame⟩ :=
        tradeAuthSolvencyAndFrame_proved c pid ms sg ix S.bounds hLive hPos hOp hOk
      have hl := congrArg (List.map TxAccMeta.key) (hL.symm.trans hMs')
      simp only [Percolator.Verify.PromiseCoreKernelFwd.tradeMetas, List.map_cons, List.map_nil, List.cons.injEq] at hl
      obtain ⟨e0, e1, e2, _, e4, _, _⟩ := hl
      rw [e0] at fd book frame
      rw [e1] at fm2 book frame
      rw [e2] at fL2 bL frame
      rw [e4] at fS2 bS frame
      obtain rfl := Option.some.inj (fm2.symm.trans fm)
      obtain rfl := Option.some.inj (fL2.symm.trans fL)
      obtain rfl := Option.some.inj (fS2.symm.trans fS)
      have hy := hR'
      have hOiL : (byteArrayReadU64 ix 2).toNat ≤
          (Market.readBytes (x.acct 1).data).oiLong.toNat := by
        have a := UInt64.le_iff_toNat_le.mp hy.size.2.1
        have b := UInt64.le_iff_toNat_le.mp hy.unred.2.2.1
        have e := congrArg UInt64.toNat hy.unred.1
        omega
      have hOiS : (byteArrayReadU64 ix 2).toNat ≤
          (Market.readBytes (x.acct 1).data).oiShort.toNat := by
        have a := UInt64.le_iff_toNat_le.mp hy.size.2.2
        have b := UInt64.le_iff_toNat_le.mp hy.unred.2.2.2
        have e := congrArg UInt64.toNat hy.unred.2.1
        omega
      have hq0 : 0 < (byteArrayReadU64 ix 2).toNat := UInt64.lt_iff_toNat_lt.mp hq
      have sL := Percolator.Verify.RiskTradeArith.sideMkt_oiLong
        (Market.readBytes (x.acct 1).data) (byteArrayReadU64 ix 2) hOiL
      have sS := Percolator.Verify.RiskTradeArith.sideMkt_oiShort
        (Market.readBytes (x.acct 1).data) (byteArrayReadU64 ix 2) hOiS
      have eL : (Market.readBytes m2.data).oiLong =
          (sideMkt (Market.readBytes (x.acct 1).data) (byteArrayReadU64 ix 2)).oiLong :=
        (congrArg Market.oiLong hm').trans rfl
      have eS : (Market.readBytes m2.data).oiShort =
          (sideMkt (Market.readBytes (x.acct 1).data) (byteArrayReadU64 ix 2)).oiShort :=
        (congrArg Market.oiShort hm').trans rfl
      exact ⟨d', m2, pL2, pS2, fd, fm, fL, fS, book, bL, bS, frame,
        eL.symm ▸ sL, eS.symm ▸ sS, by rw [eL]; omega, by rw [eS]; omega, hIm,
        iL, iS, hiL, hiS, hLegs⟩
    have hBwd : coreOk c pid ms sg ix = true →
        op11Auth x s c ∧ True ∧ op11Gate health x s c ∧ SplPre none x c := by
      intro hOk
      obtain ⟨dex, mkt, pflL, ownerL, pflS, ownerS, rest, _, _, _, _, hL, _, _, md, ld, sd,
        lo, sgL, so, sgS, _, hq, hpx, _⟩ :=
        tradeAuthSolvencyAndFrame_proved c pid ms sg ix S.bounds hLive hPos hOp hOk
      have hl := congrArg (List.map TxAccMeta.key) (hL.symm.trans hMs')
      simp only [Percolator.Verify.PromiseCoreKernelFwd.tradeMetas, List.map_cons, List.map_nil, List.cons.injEq] at hl
      obtain ⟨e0, e1, e2, e3, e4, e5, _⟩ := hl
      rw [e1, e0] at md
      rw [e2, e0] at ld
      rw [e4, e0] at sd
      rw [e2, e3] at lo
      rw [e4, e5] at so
      rw [e3] at sgL
      rw [e5] at sgS
      change ix.size = 18 at hSz
      rw [ite_eq_left (show 18 ≤ ix.size by omega)] at hpx
      exact ⟨⟨decide_eq_true sgL, decide_eq_true sgS, md, ld, sd, lo, so⟩, trivial,
        ⟨hq, hpx⟩, trivial⟩
    refine ⟨⟨fun h => hBwd (coreOk_eq ▸ h), fun h => coreOk_eq ▸ (hFwd h).1⟩, ⟨?_, ?_⟩, ?_,
      fun h => run_eq ▸ (hFwd h).2⟩
    · intro hF h
      rw [coreOk_eq, (hFwd h).1] at hF
      cases hF
    · intro hN
      cases hOk : (coreDispatch .classic).ok c pid ms sg ix with
      | false => rfl
      | true => exact absurd (hBwd (coreOk_eq ▸ hOk)) hN
    · intro hN
      rw [run_eq]
      refine run_of_not_ok ?_
      cases hOk : coreOk c pid ms sg ix with
      | false => rfl
      | true => exact absurd (hBwd hOk) hN
  · exact fun c pid ms sg ix hB hPos hOp _ hDup => op11_reject_dup hB hPos hOp (.inl hDup)
  · exact fun c pid ms sg ix hB hPos hOp _ hShort => op11_reject_dup hB hPos hOp (.inr hShort)

/-! ### 3. Non-vacuity on `wChain` -/

/-- The domain, authorization and gate all hold on the concrete `wChain` (a partial off-mark
    reduce), and the compiled dispatch succeeds there. -/
theorem op11_reduce_nonvacuous :
    ∃ (S : PrefixWithDup 6 trade6Roles wChain wMetas [wk 13, wk 15] wIx (wk 1)),
      let x := Query.inputs wChain wMetas [wk 13, wk 15] wIx (wk 1)
        (resolvedSlotIdx trade6Roles wMetas S.lenLe)
      let s : Scope := ⟨wk 1, wMetas, [wk 13, wk 15]⟩
      byteArrayRead wIx 0 = IxOp.trade ∧ byteArrayRead wIx 1 = 1 ∧
      op11ReducePre x s wChain ∧ op11Auth x s wChain ∧ op11Gate .perLeg x s wChain ∧
      (coreDispatch .classic).ok wChain (wk 1) wMetas [wk 13, wk 15] wIx = true := by
  have L : LocalTxSetup wChain wMetas [wk 13, wk 15] wIx (wk 1) :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hPos : 0 < wIx.size := by decide
  have hOp : byteArrayRead wIx 0 = IxOp.trade := by decide
  obtain ⟨t, _, run, _⟩ := partial_witness
  have hOk : coreOk wChain (wk 1) wMetas [wk 13, wk 15] wIx = true := by
    unfold coreOk Contract.succeeded
    rw [run]
  have hLen : 6 ≤ wMetas.length := by decide
  have hRoles := (rolesAccept_or_dupViolates (roles := trade6Roles) (by
    intro i
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, hn⟩
    all_goals first
      | trivial
      | exact ⟨show 3 < 5 by decide, rfl⟩
      | (exfalso; omega)) hLen).resolve_right
      (op11_roles_of_ok L.bounds hPos hOp hOk).2
  have others : ∀ n : Fin 8, n.val ≠ 0 → (wL (wPfl 14 15 2 1) n.val).active = 0 := by
    decide +kernel
  refine ⟨⟨L.bounds, hLen, hRoles⟩, hOp, by decide, ?_, ?_, ?_, coreOk_eq.trans hOk⟩
  · have hN : (wMetas.map TxAccMeta.key).Nodup := by decide +kernel
    have hSz : ∀ m ∈ wMetas, (wChain.acctOrEmpty m.key).data.size ≤
        MAX_PERMITTED_DATA_LENGTH := by decide +kernel
    have hF : Funded wChain wMetas := by unfold Funded; decide +kernel
    have own : (wChain.acctOrEmpty (wk 10)).owner = wk 1 ∧
        (wChain.acctOrEmpty (wk 11)).owner = wk 1 ∧ (wChain.acctOrEmpty (wk 12)).owner = wk 1 ∧
        (wChain.acctOrEmpty (wk 14)).owner = wk 1 := by decide +kernel
    have size : (wChain.acctOrEmpty (wk 10)).data.size = Dex.size.toNat ∧
        (wChain.acctOrEmpty (wk 11)).data.size = Market.size.toNat ∧
        (wChain.acctOrEmpty (wk 12)).data.size = PflOff.size.toNat ∧
        (wChain.acctOrEmpty (wk 14)).data.size = PflOff.size.toNat := by decide +kernel
    have magic : (Dex.readBytes (wChain.acctOrEmpty (wk 10)).data).magic = MAGIC_DEX ∧
        (Market.readBytes (wChain.acctOrEmpty (wk 11)).data).magic = MAGIC_MARKET ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 12)).data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 14)).data).magic = MAGIC_PORTFOLIO := by
      decide +kernel
    have hIx : wIx.size = 18 := by decide
    refine ⟨rfl, hN, hSz, hIx, hF, own, size, magic, 0, 0, by decide, by decide, fun _ _ S => ?_⟩
    change LocalTxSetup wChain wMetas [wk 13, wk 15] wIx (wk 1) at S
    have f1 := S.facts 1 (by decide)
    have lgS : ∀ j : UInt64, j.toNat < 8 →
        Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 4)) j) =
          wL (wPfl 14 15 2 1) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 4) j ▸
      S.readArray ⟨4, by decide⟩ legLayout (svm_codec Leg)
        (by decide +kernel : legLayout.totalSize ≤ (wPfl 14 15 2 1).data.size) (by decide) hj
    have lgL : ∀ j : UInt64, j.toNat < 8 →
        Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2)) j) =
          wL (wPfl 12 13 1 2) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 2) j ▸
      S.readArray ⟨2, by decide⟩ legLayout (svm_codec Leg)
        (by decide +kernel : legLayout.totalSize ≤ (wPfl 12 13 1 2).data.size) (by decide) hj
    change ReduceHyps (AccountView.dataPtr (S.slots.slotPtr 2))
      (AccountView.dataPtr (S.slots.slotPtr 4)) 0 0 (AccountView.keyPtr (S.slots.slotPtr 1))
      S.slots.sPre 1 wM (wH (wPfl 12 13 1 2)) (wL (wPfl 12 13 1 2) 0) (wH (wPfl 14 15 2 1))
      (wL (wPfl 14 15 2 1) 0) (byteArrayReadU64 wIx 2) (byteArrayReadU64 wIx 10)
    exact ⟨f1.keySpan, ⟨(show readPubkey _ _ = wk 11 from f1.key).trans
        (by decide +kernel : wk 11 = (wL (wPfl 12 13 1 2) 0).market),
        (by decide +kernel : (wL (wPfl 14 15 2 1) 0).market = wk 11).trans
          (by decide +kernel : wk 11 = (wL (wPfl 12 13 1 2) 0).market)⟩,
      .inl (by decide +kernel),
      ⟨show (Leg.read _ _).active ≠ 0 ∧ _ from (lgL 0 (by decide)).symm ▸ by decide +kernel,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      ⟨show (Leg.read _ _).active ≠ 0 ∧ _ from (lgS 0 (by decide)).symm ▸ by decide +kernel,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      by decide +kernel, by decide +kernel, wFit _ (.inl rfl), wFit _ (.inr rfl),
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, fun _ _ => by
        rw [ite_eq_left (by decide +kernel : byteArrayReadU64 wIx 10 > wM.markPrice)]
        exact ⟨by decide +kernel, by decide +kernel, fun j hj ne => .inl
          ((congrArg Leg.active (lgS j hj)).trans
            (others ⟨j.toNat, hj⟩ fun e => ne (UInt64.toNat_inj.mp e)))⟩⟩
  · have sg : decide (wk 13 ∈ [wk 13, wk 15]) = true ∧ decide (wk 15 ∈ [wk 13, wk 15]) = true := by
      decide +kernel
    have link : (Market.readBytes (wChain.acctOrEmpty (wk 11)).data).dex = wk 10 ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 12)).data).dex = wk 10 ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 14)).data).dex = wk 10 ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 12)).data).owner = wk 13 ∧
        (PortfolioHeader.readBytes (wChain.acctOrEmpty (wk 14)).data).owner = wk 15 := by
      decide +kernel
    exact ⟨sg.1, sg.2, link⟩
  · have g : 0 < byteArrayReadU64 wIx 2 ∧ byteArrayReadU64 wIx 10 ≤ MAX_PRICE := by decide +kernel
    exact g

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Core.Proofs.RiskTrade."

end Percolator.Core.Proofs.RiskTrade
