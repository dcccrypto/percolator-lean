import LeanSVM.Verify.ExitViewAuto
/-
  Percolator.Verify.PromiseCoreTradeFwd
  Forward existence of the compiled Core `Trade` (`Op 11`), mode 1: a bilateral reduce-only close, PARTIAL or FULL
  on each side, on or off the mark (#199). Every proof is closed: no hypothesis is an execution fact.
  * `handleTrade_wire`: under `TradeWire` the compiled handler passes every account, signer, owner, magic and link
    check, stages its stack blocks and reaches `tradeCore` in a `Staged` state (continuation form). Scope: exactly
    six accounts, an 18-byte instruction, mode byte `1`.
  * `tradeCore_close_fwd`: from a staged state the compiled `tradeCore` SUCCEEDS and ends `Reduced`.
  * `core_dispatch_bilateral_reduce_close_exists`: over ANY chain and `LocalTxSetup` of the six `Trade` accounts
    meeting `TradeWire` and `ReduceHyps`, compiled `Core.dispatch` returns `.ok`, the transaction is an `ExitStep`
    confined to the DEX, market and two portfolios, the COMMITTED market is `bilatMkt` (each side loses `qty`,
    `activeLegs` drops by one per leg closed in full), and the run's post-state is `Reduced`: each leg slot is
    zeroed iff closed in full and is its exact reduced record otherwise, and both headers are exact, spread
    included. The portfolios are not read back from the committed chain here.
  Scope (`ReduceHyps`): both legs the first match of the market and settled (`entryK = k`, `posPnl = 0`), unreduced
  sides (`oi = rawBasis`, no ADL), `0 < qty ≤ rawBasis` on each side, `SyncFits` no-wrap bounds. OFF the mark the
  spread payer's own leg must be closed in FULL (`PayerOk`), while the receiver may close partially.
  NOT proved here: an off-mark reduce whose payer keeps an open leg, ADL-reduced sides, unsettled legs.
  * `partial_witness`: the premises hold on the concrete chain `wChain` (a partial off-mark reduce).
-/
import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreWindDownFwd
import Percolator.Verify.TypedTradeDslBridge

namespace Percolator.Verify.PromiseCoreKernelFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ExecAuto Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TxForward ConstructiveChainAuto ConstructiveExitAuto
open Percolator.Verify.TypedChainComposition (route)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route witPolicy wk wb)

/-! ## 1. The `handleTrade` wire: account prefix and stack staging -/
/-- The `tradeCore` entry state `s` staged by `handleTrade` from the serialized input `s0`: all non-stack memory
    is preserved (`base`, an empty write wall), 256 bytes of aligned stack remain, the slot is unchanged, and the
    `TradeArgs` block at `args` holds the market key pointer `kp`, mode `1`, `allowWideClose = 1`, `qty`, `px`. -/
structure Staged (s0 s : SvmState) (args kp qty px : UInt64) : Prop where
  base : MemStackOr s0 s (fun _ => False)
  room : StackRoom s 256
  align : s.stackSp.toNat % 8 = 0
  slot : s.slot = s0.slot
  aKey : s.readU64 (args + TradeArgs.mktKeyOff) = kp
  aMode : s.readU8 (args + TradeArgs.modeOff) = 1
  aWide : s.readU8 (args + TradeArgs.allowWideCloseOff) = 1
  aQty : s.readU64 (args + TradeArgs.qtyOff) = qty
  aPx : s.readU64 (args + TradeArgs.execPriceOff) = px
/-- The six `Trade` accounts: DEX, market, long portfolio, its owner, short portfolio, its owner. -/
def tradeMetas (dex mkt pL oL pS oS : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pL, true⟩, ⟨oL, false⟩, ⟨pS, true⟩, ⟨oS, false⟩]
theorem allocAt (p size sz : UInt64) (s : SvmState) (hk : (size + 7 &&& 0xFFFFFFFFFFFFFFF8) = sz)
    (h : s.stackSp.toNat = p.toNat + sz.toNat) : stackAlloc size s = .ok p { s with stackSp := p } :=
  (stackAlloc_ok_iff ..).mpr ⟨UInt64.toNat_inj.mp (by
    rw [hk, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega), rfl⟩
theorem so64 {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (a v : UInt64)
    (b : a.toNat + 8 ≤ STACK_MEM_HI.toNat) : MemStackOr s0 (s.writeU64 a v) (fun _ => False) :=
  h.trans_same (WireAuto.CpiBufAuto.stackOnly_writeU64 v b)
theorem so8 {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (a : UInt64) (v : UInt8)
    (b : a.toNat + 1 ≤ STACK_MEM_HI.toNat) : MemStackOr s0 (s.writeU8 a v) (fun _ => False) :=
  h.trans_same (WireAuto.CpiBufAuto.stackOnly_writeU8 v b)
theorem soSp {s0 s : SvmState} (h : MemStackOr s0 s (fun _ => False)) (p : UInt64) :
    MemStackOr s0 { s with stackSp := p } (fun _ => False) := h
/-- Skip one disjoint 8-byte stack write under an 8-byte read (literal addresses). -/
local macro "sk" : term => `(SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide))
/-- Wire syntax: slot-bound proof, account pointer and data pointer of slot `i`. -/
scoped macro "slot!" : term => `(by simp [tradeMetas])
scoped notation "ptr" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
scoped notation "dat" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)
section Wire
variable {c : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pL oL pS oS : Pubkey}
theorem unpack_ok (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) :
    TxExecState (fun _ => False) (TradePrefixAccs.unpack ACC_MEM_LO) S.slots.sPre
      (ptr S 0, ptr S 1, ptr S 2, ptr S 3, ptr S 4, ptr S 5, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr)
      S.slots.sPre := by
  apply fwd_of_eq
  unfold TradePrefixAccs.unpack
  refine (bind_ok_iff ..).mpr ⟨_, _, (fwd_parse6 S.slots (Nat.le_refl 6)).run, ?_⟩
  iterate 5 refine (bind_ok_iff ..).mpr ⟨_, _,
    (AccountView.requireNonDup_ok_iff ..).mpr ⟨(S.facts _ slot!).marker, rfl⟩, ?_⟩
  exact (bind_ok_iff ..).mpr
    ⟨ptr S 5, _, (AccountView.resolveDup_ok_iff ..).mpr ⟨rfl, .inl ⟨(S.facts 5 slot!).marker, rfl⟩⟩, rfl⟩
/-- Wire premises of a 6-account mode-1 `Trade`: instruction bytes, both owners sign, the four state accounts are
    program-owned with exact sizes, and the decoded input records carry the magics, DEX links and owners. -/
structure TradeWire (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) (D : Dex) (M : Market)
    (HL HS : PortfolioHeader) : Prop where
  ix : ix.size = 18 ∧ byteArrayRead ix 1 = 1 ∧ byteArrayReadU64 ix 10 ≤ MAX_PRICE
  sig : oL ∈ signers ∧ oS ∈ signers
  own : ∀ k ∈ [dex, mkt, pL, pS], (c.acctOrEmpty k).owner = pid
  size : (c.acctOrEmpty dex).data.size = Dex.size.toNat ∧ (c.acctOrEmpty mkt).data.size = Market.size.toNat ∧
    (c.acctOrEmpty pL).data.size = PflOff.size.toNat ∧ (c.acctOrEmpty pS).data.size = PflOff.size.toNat
  rd : Dex.read S.slots.sPre (dat S 0) = D
  rm : Market.read S.slots.sPre (dat S 1) = M
  hl : PortfolioHeader.read S.slots.sPre (dat S 2) = HL
  hs : PortfolioHeader.read S.slots.sPre (dat S 4) = HS
  magic : D.magic = MAGIC_DEX ∧ M.magic = MAGIC_MARKET ∧ HL.magic = MAGIC_PORTFOLIO ∧ HS.magic = MAGIC_PORTFOLIO
  link : M.dex = dex ∧ HL.dex = dex ∧ HS.dex = dex ∧ HL.owner = oL ∧ HS.owner = oS
private theorem acctOk (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) (j : Nat)
    (hj : j < 6) (k : Pubkey) (a : S.slots.acct ⟨j, hj⟩ = c.acctOrEmpty k)
    (hw : (tradeMetas dex mkt pL oL pS oS)[j].isWritable = true) (ho : (c.acctOrEmpty k).owner = pid)
    {sz : UInt64} (hs : (c.acctOrEmpty k).data.size = sz.toNat) {mg : UInt32}
    (hm : S.slots.sPre.readU32 (dat S j + 0) = mg) :
    S.slots.sPre.readU8 (ptr S j + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey S.slots.sPre (AccountView.ownerPtr (ptr S j)) = readPubkey S.slots.sPre S.slots.progIdPtr ∧
      S.slots.sPre.readU64 (ptr S j + ABI.accDataLenOffset) = sz ∧ S.slots.sPre.readU32 (dat S j) = mg :=
  let f := S.facts j hj
  ⟨f.writable_ne (S.metaWritable ⟨j, hj⟩ hw), f.owned ((congrArg ChainAcct.owner a).trans ho),
    (f.dataLen.trans (congrArg UInt64.ofNat ((congrArg (·.data.size) a).trans hs))).trans (UInt64.ofNat_toNat ..),
    u64_add_0 (dat S j) ▸ hm⟩
private theorem slotKeyLink (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) (j i : Nat)
    {off : UInt64} {k : Pubkey} (h1 : readPubkey S.slots.sPre (dat S j + off) = k)
    (h2 : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S i)) = k) :
    readPubkey S.slots.sPre (dat S j + off) = readPubkey S.slots.sPre (AccountView.keyPtr (ptr S i)) :=
  h1.trans h2.symm
theorem handleTrade_wire (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) {D : Dex} {M : Market}
    {HL HS : PortfolioHeader} (w : TradeWire S D M HL HS) {Q : SvmState → Prop}
    (core : ∀ s args, Staged S.slots.sPre s args (AccountView.keyPtr (ptr S 1)) (byteArrayReadU64 ix 2)
      (byteArrayReadU64 ix 10) → ∃ t, tradeCore (dat S 0) (dat S 1) (dat S 2) (dat S 4) args s = .ok () t ∧ Q t) :
    ∃ t, handleTrade ACC_MEM_LO S.slots.sPre = .ok () t ∧ Q t := by
  obtain ⟨⟨len, mode, px⟩, sig, own, size, rd, rm, hl, hs, magic, link⟩ := w
  have hp := unpack_ok S
  have ⟨w₀, o₀, l₀, g₀⟩ := acctOk S 0 (by decide) dex (S.acct_eq ⟨0, slot!⟩ dex) rfl (own dex (by simp)) size.1
    ((congrArg Dex.magic rd).trans magic.1)
  have ⟨w₁, o₁, l₁, g₁⟩ := acctOk S 1 (by decide) mkt (S.acct_eq ⟨1, slot!⟩ mkt) rfl (own mkt (by simp)) size.2.1
    ((congrArg Market.magic rm).trans magic.2.1)
  have ⟨w₂, o₂, l₂, g₂⟩ := acctOk S 2 (by decide) pL (S.acct_eq ⟨2, slot!⟩ pL) rfl (own pL (by simp)) size.2.2.1
    ((congrArg PortfolioHeader.magic hl).trans magic.2.2.1)
  have ⟨w₄, o₄, l₄, g₄⟩ := acctOk S 4 (by decide) pS (S.acct_eq ⟨4, slot!⟩ pS) rfl (own pS (by simp)) size.2.2.2
    ((congrArg PortfolioHeader.magic hs).trans magic.2.2.2)
  have il10 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 10) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr ((S.ixLen.trans len) ▸ by decide))
  have il18 : (TxBuilderAuto.ixSlice S.slots).len ≥ 18 := UInt64.le_iff_toNat_le.mpr ((S.ixLen.trans len) ▸ by decide)
  have g3 := (S.facts 3 slot!).signer_ne sig.1
  have g5 := (S.facts 5 slot!).signer_ne sig.2
  have kne : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 4)) := by
    rw [show readPubkey _ _ = _ from (S.facts 2 slot!).key, show readPubkey _ _ = _ from (S.facts 4 slot!).key]
    exact S.key_ne (i := ⟨2, slot!⟩) (j := ⟨4, slot!⟩) (fun h => by cases h)
  have k1 := slotKeyLink S 1 0 ((congrArg Market.dex rm).trans link.1) (S.facts 0 slot!).key
  have k2 := slotKeyLink S 2 0 ((congrArg PortfolioHeader.dex hl).trans link.2.1) (S.facts 0 slot!).key
  have k3 := slotKeyLink S 4 0 ((congrArg PortfolioHeader.dex hs).trans link.2.2.1) (S.facts 0 slot!).key
  have k4 := slotKeyLink S 2 3 ((congrArg PortfolioHeader.owner hl).trans link.2.2.2.1) (S.facts 3 slot!).key
  have k5 := slotKeyLink S 4 5 ((congrArg PortfolioHeader.owner hs).trans link.2.2.2.2) (S.facts 5 slot!).key
  have pv := S.ixWord 10 (len ▸ by decide)
  have qv := S.ixWord 2 (len ▸ by decide)
  have pxr : decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 10) ≤ MAX_PRICE) = true :=
    decide_eq_true (pv.symm ▸ px)
  have md : S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = 1 :=
    (S.ixByte 1 (len ▸ by decide)).trans mode
  have hn : S.slots.sPre.readU64 ACC_MEM_LO = 6 := by
    obtain ⟨n, s1, h1, h2⟩ := (bind_ok_iff ..).mp (fwd_parseIxOnly S.slots).run
    obtain ⟨rfl, rfl⟩ := (rawLoadU64_ok_iff ..).mp h1
    obtain ⟨_, _, _, h3⟩ := (bind_ok_iff ..).mp h2
    obtain ⟨_, _, _, h4⟩ := (bind_ok_iff ..).mp h3
    exact (congrArg (·.1) ((pure_ok_iff ..).mp h4).1).symm
  have sp : S.slots.sPre.stackSp = STACK_MEM_HI := rfl
  clear rd rm hl hs
  unfold handleTrade
  generalize hsP : TxSlotBundle.sPre S.slots = sPre at *
  generalize TxBuilderAuto.ixSlice S.slots = ixs at *
  show ∃ t, _ = SvmStep.ok () t ∧ _
  iterate 26 svm_fwd_step using [hp]
  subst hsP
  rw [md, qv, pv]
  refine unitRun ?_
  refine ExecOk.bind_of_eq (allocAt (STACK_MEM_HI - 8) 8 8 _ (by decide)
    (sp ▸ (by decide : STACK_MEM_HI.toNat = (STACK_MEM_HI - 8).toNat + (8 : UInt64).toNat))) ?_
  refine ExecOk.bind_of_eq rfl ?_
  refine ExecOk.bind_of_eq (allocAt (STACK_MEM_HI - 48) 40 40 _ (by decide)
    (by decide : (STACK_MEM_HI - 8).toNat = (STACK_MEM_HI - 48).toNat + (40 : UInt64).toNat)) ?_
  iterate 5 refine ExecOk.bind_of_eq rfl ?_
  refine ExecOk.bind_of_eq (allocAt (STACK_MEM_HI - 88) 40 40 _ (by decide)
    (by decide : (STACK_MEM_HI - 48).toNat = (STACK_MEM_HI - 88).toNat + (40 : UInt64).toNat)) ?_
  iterate 6 refine ExecOk.bind_of_eq rfl ?_
  rw [ite_eq_right (by decide)]
  refine (fun st => let ⟨t, run, post⟩ := core _ (STACK_MEM_HI - 88) st
    ⟨(), t, run, post⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · iterate 3 refine so64 ?_ _ _ (by decide)
    refine so8 ?_ _ _ (by decide)
    iterate 2 refine so64 ?_ _ _ (by decide)
    refine soSp ?_ _
    iterate 5 refine so64 ?_ _ _ (by decide)
    refine soSp ?_ _
    refine so64 ?_ _ _ (by decide)
    exact soSp (MemStackOr.refl _ _) _
  · exact (by decide : 256 ≤ (STACK_MEM_HI - 88).toNat ∧ (STACK_MEM_HI - 88).toNat ≤ STACK_MEM_HI.toNat)
  · exact (by decide : (STACK_MEM_HI - 88).toNat % 8 = 0)
  · rfl
  · exact Eq.trans sk (Eq.trans sk (Eq.trans sk ((readU64_writeU8_field_disj _ _ _ _ _ (by decide) (by decide)
      (by decide)).trans (Eq.trans sk (SvmState.readU64_writeU64_same _ _ _)))))
  · iterate 3 rw [readU8_writeU64_field_disj _ (STACK_MEM_HI - 88) _ _ _ (by decide) (by decide) (by decide)]
    rw [readU8_writeU8_ne _ _ _ _ (by decide)]
    rfl
  · iterate 3 rw [readU8_writeU64_field_disj _ (STACK_MEM_HI - 88) _ _ _ (by decide) (by decide) (by decide)]
    exact readU8_writeU8_same _ _ _
  · exact Eq.trans sk (Eq.trans sk (SvmState.readU64_writeU64_same _ _ _))
  · exact Eq.trans sk (SvmState.readU64_writeU64_same _ _ _)
end Wire

/-! ## 2. Reduce premises and post-state -/
/-- Header and leg of one side after the two syncs of a reduce by `qty` at slot `cur`: the settle-sync against `M`,
    then the debit by `qty` re-synced against the reduced market. -/
def redHdr (H : PortfolioHeader) (L : Leg) (M : Market) (cur qty : UInt64) : PortfolioHeader :=
  refHdr (refHdr H L M) (debitLeg (refLeg H L M cur) qty) (sideMkt M qty)
def redLeg (H : PortfolioHeader) (L : Leg) (M : Market) (cur qty : UInt64) : Leg :=
  refLeg (refHdr H L M) (debitLeg (refLeg H L M cur) qty) (sideMkt M qty) cur
/-- The spread word moved between the two capitals. -/
def spreadOf (qty px mark : UInt64) : UInt64 := .ofNat (spreadNat qty px mark)
/-- The reduced leg keeps `active` and `posPnl`, loses `qty` of basis, and a leg closed in full is flat with no lock. -/
theorem redLeg_facts (H : PortfolioHeader) (L : Leg) (M : Market) (cur qty : UInt64) :
    (redLeg H L M cur qty).active = L.active ∧ (redLeg H L M cur qty).posPnl = L.posPnl ∧
      (redLeg H L M cur qty).rawBasis = L.rawBasis - qty ∧
      (L.rawBasis = qty → (redLeg H L M cur qty).side = SIDE_FLAT ∧ (redLeg H L M cur qty).lockedMm = 0) := by
  have z0 : ∀ o c t : UInt64, (lockRebal o 0 c t).1 = 0 := fun o c t => by grind [lockRebal]
  unfold redLeg debitLeg
  split
  · refine ⟨rfl, rfl, rfl, fun _ => ⟨rfl, ?_⟩⟩
    show (lockRebal _ (UInt64.ofNat (newMarginNat _ _ _)) _ _).1 = 0
    rw [(flat_margin rfl _ _).2]
    exact z0 _ _ _
  · exact ⟨rfl, rfl, rfl, fun e => absurd e ‹_›⟩
/-- Gate premise of the spread payer. Scope: its leg is closed in FULL and every other slot of its portfolio is
    inactive or flat (so the freshness loop reads no market), and the IM left fits under total capital net of the
    spread `sp`. A payer that keeps an open leg is NOT covered. -/
def PayerOk (p i : UInt64) (s : SvmState) (cur : UInt64) (H : PortfolioHeader) (L : Leg) (M : Market) (qty : UInt64)
    (sp : Nat) : Prop :=
  L.rawBasis = qty ∧ (redHdr H L M cur qty).totalIm.toNat + sp ≤
    (redHdr H L M cur qty).capital.toNat + (redHdr H L M cur qty).totalLockedMm.toNat ∧
  ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read s (legPtrAt p j)).active = 0 ∨ (Leg.read s (legPtrAt p j)).side = SIDE_FLAT
/-- Premises of a mode-1 bilateral reduce of `qty` at `px` (PARTIAL or FULL, each side on its own), on the typed
    records decoded from the serialized input `s` at slot `cur`. The spread is funded from the payer's free capital
    after the reduce (`pay`), and off the mark the payer meets `PayerOk` (`gate`). -/
structure ReduceHyps (pL pS iL iS kp : UInt64) (s : SvmState) (cur : UInt64) (M : Market) (HL : PortfolioHeader)
    (LL : Leg) (HS : PortfolioHeader) (LS : Leg) (qty px : UInt64) : Prop where
  vKey : SpanValid kp 32
  key : readPubkey s kp = LL.market ∧ LS.market = LL.market
  status : M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN
  hitL : LegMatch s pL M.marketId iL ∧ ∀ j : UInt64, j.toNat < iL.toNat → ¬ LegMatch s pL M.marketId j
  hitS : LegMatch s pS M.marketId iS ∧ ∀ j : UInt64, j.toNat < iS.toNat → ¬ LegMatch s pS M.marketId j
  side : LL.side = SIDE_LONG ∧ LS.side = SIDE_SHORT
  settled : LL.entryK = M.kLong ∧ LL.posPnl = 0 ∧ LS.entryK = M.kShort ∧ LS.posPnl = 0
  fitL : SyncFits LL M HL
  fitS : SyncFits LS M HS
  size : 0 < qty ∧ qty ≤ LL.rawBasis ∧ qty ≤ LS.rawBasis
  unred : M.oiLong = M.rawBasisLong ∧ M.oiShort = M.rawBasisShort ∧ LL.rawBasis ≤ M.rawBasisLong ∧
    LS.rawBasis ≤ M.rawBasisShort
  act : (if LL.rawBasis = qty then 1 else 0) + (if LS.rawBasis = qty then 1 else 0) ≤ M.activeLegs.toNat
  spread : spreadNat qty px M.markPrice < 2 ^ 64
  pay : if px > M.markPrice then spreadNat qty px M.markPrice ≤ (redHdr HS LS M cur qty).capital.toNat ∧
      (redHdr HL LL M cur qty).capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64
    else spreadNat qty px M.markPrice ≤ (redHdr HL LL M cur qty).capital.toNat ∧
      (redHdr HS LS M cur qty).capital.toNat + spreadNat qty px M.markPrice < 2 ^ 64
  gate : px ≠ 0 → px ≠ M.markPrice →
    if px > M.markPrice then PayerOk pS iS s cur HS LS M qty (spreadNat qty px M.markPrice)
    else PayerOk pL iL s cur HL LL M qty (spreadNat qty px M.markPrice)
/-- Exact post-state of the reduce: only the four accounts are written, the market is `bilatMkt`, each leg slot is
    zeroed when closed in full and is its `redLeg` otherwise, and each header is its `redHdr` with the spread moved
    between the two capitals (the short side pays above the mark, the long side below). -/
def Reduced (d m pL pS iL iS : UInt64) (s t : SvmState) (cur : UInt64) (M : Market) (HL : PortfolioHeader) (LL : Leg)
    (HS : PortfolioHeader) (LS : Leg) (qty px : UInt64) : Prop :=
  MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan pL PflOff.size x ∨
    inSpan pS PflOff.size x) ∧
  Market.read t m = bilatMkt M LL LS qty ∧
  Leg.read t (legPtrAt pL iL) = (if LL.rawBasis = qty then zeroLeg else redLeg HL LL M cur qty) ∧
  Leg.read t (legPtrAt pS iS) = (if LS.rawBasis = qty then zeroLeg else redLeg HS LS M cur qty) ∧
  PortfolioHeader.read t pL = (if px > M.markPrice
    then { redHdr HL LL M cur qty with capital := (redHdr HL LL M cur qty).capital + spreadOf qty px M.markPrice }
    else { redHdr HL LL M cur qty with capital := (redHdr HL LL M cur qty).capital - spreadOf qty px M.markPrice }) ∧
  PortfolioHeader.read t pS = (if px > M.markPrice
    then { redHdr HS LS M cur qty with capital := (redHdr HS LS M cur qty).capital - spreadOf qty px M.markPrice }
    else { redHdr HS LS M cur qty with capital := (redHdr HS LS M cur qty).capital + spreadOf qty px M.markPrice })

/-! ## 3. `tradeCore`, mode 1, and the dispatch headline -/
/-- **`tradeCore`, mode 1, bilateral reduce (partial or full, on or off the mark).** From the staged entry state
    the compiled `tradeCore` SUCCEEDS and ends `Reduced`. -/
theorem tradeCore_close_fwd {d m pL pS iL iS args kp cur : UInt64} (q : QFrame d m pL pS) (hiL : iL.toNat < 8)
    (hiS : iS.toNat < 8) {s0 s : SvmState} {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    {qty px : UInt64} (u0 : Duo d m pL pS iL iS s0 s0 D M HL LL HS LS) (st : Staged s0 s args kp qty px)
    (hc : s0.slot = cur) (h : ReduceHyps pL pS iL iS kp s0 cur M HL LL HS LS qty px) :
    ∃ t, tradeCore d m pL pS args s = .ok () t ∧ Reduced d m pL pS iL iS s0 t cur M HL LL HS LS qty px := by
  refine unitRun ?_
  obtain ⟨base, room, align, slot, aKey, aMode, aWide, aQty, aPx⟩ := st
  have u := u0.stack q hiL hiS base
  obtain ⟨v, sp0⟩ : ∃ v, s.stackSp = v := ⟨_, rfl⟩
  have c := u.cl
  obtain ⟨vKey, key, status, hitL, hitS, side, settled, fitL, fitS, hq, unred, act, spread, pay, gate⟩ := h
  unfold tradeCore TradeArgs.get_mktKey TradeArgs.get_mode TradeArgs.get_allowWideClose TradeArgs.get_qty
    TradeArgs.get_execPrice TradeArgs.get_freshCtx
  repeat kt
  rw [aQty, aMode, aPx, aWide, aKey]
  ktr (decide_eq_true hq.1)
  kt
  obtain ⟨_, t1, cert, rfl, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) align
  refine ExecOk.bind_of_eq (clock_eq cert.run) ?_
  have u := u.stack q hiL hiS cert.mem
  have c := u.cl
  have room := room_sub40 room sp1
  obtain ⟨v, sp0⟩ : ∃ v, t1.stackSp = v := ⟨_, rfl⟩
  have bm := base.trans_same cert.mem
  have hm (p : UInt64) (hp : PFrame d m p) (j : UInt64) (hj : j.toNat < 8) := legMatch_stack hp bm M.marketId hj
  have kT : readPubkey t1 kp = LL.market := (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt vKey.2) bm
    fun x hx k => k.elim (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans vKey.1 hx.1) lt)) id).trans key.1
  have rSs : t1.readU8 (legPtrAt pS iS + Leg.sideOff) = LS.side :=
    ((Leg.get_side_ok_iff _ _ t1 t1).mp rfl).1.trans (congrArg Leg.side u.ls)
  rw [slot.trans hc]
  kt
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  ktr (by simpa using status)
  refine ExecOk.bind_of_eq (findLegLoop_fwd pL _ iL _ hiL ((hm pL q.l iL hiL).mpr hitL.1) fun j hj k =>
    hitL.2 j hj ((hm pL q.l j (by omega)).mp k)) ?_
  refine ExecOk.bind_of_eq (findLegLoop_fwd pS _ iS _ hiS ((hm pS q.s iS hiS).mpr hitS.1) fun j hj k =>
    hitS.2 j hj ((hm pS q.s j (by omega)).mp k)) ?_
  ktr (Bool.and_eq_true_iff.mpr ⟨decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hiL),
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hiS)⟩)
  refine ExecOk.bind_of_eq ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market u.ll).trans kT.symm, rfl⟩) ?_
  refine ExecOk.bind_of_eq
    ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market u.ls).trans (key.2.trans kT.symm), rfl⟩) ?_
  kt
  refine ExecOk.bind_of_eq rfl ?_
  rw [rSs]
  ktr (by simp [side.1, side.2])
  obtain ⟨t2, run2, sy2⟩ := settleAndRefreshLeg_fwd q.l hiL cur false u.cl
    (room.mono (by omega)) fitL (fun _ _ => settled.1.trans (congrArg (kSideOf M) side.1).symm) settled.2.1
  refine ExecOk.bind_of_eq run2 ?_
  have u := u.onL q hiL hiS sy2.ref.2
  have room := StackStep.room_after (need := 176) (k := 40) room sy2.ref.1
  obtain ⟨t3, run3, sy3⟩ := settleAndRefreshLeg_fwd q.s hiS cur false u.cs
    (room.mono (by omega)) fitS (fun _ _ => settled.2.2.1.trans (congrArg (kSideOf M) side.2).symm) settled.2.2.2
  refine ExecOk.bind_of_eq run3 ?_
  have u := u.onS q hiL hiS sy3.ref.2
  have room := StackStep.room_after (need := 136) (k := 40) room sy3.ref.1
  have c := u.cl
  obtain ⟨v, sp0⟩ : ∃ v, t3.stackSp = v := ⟨_, rfl⟩
  have rSr : t3.readU64 (legPtrAt pS iS + Leg.rawBasisOff) = LS.rawBasis :=
    (((Leg.get_rawBasis_ok_iff _ _ t3 t3).mp rfl).1.trans (congrArg Leg.rawBasis u.ls)).trans rfl
  iterate 3 kt
  refine ExecOk.bind_of_eq rfl ?_
  rw [rSr]
  iterate 2 kt
  rw [← unred.1, ← unred.2.1]
  refine ExecOk.bind_of_eq (sideCapAndRed_fwd _ _ _ _ hq.1 hq.2.1 (unred.1 ▸ unred.2.2.1)) ?_
  refine ExecOk.bind_of_eq (sideCapAndRed_fwd _ _ _ _ hq.1 hq.2.2 (unred.2.1 ▸ unred.2.2.2)) ?_
  have nl : LS.side ≠ SIDE_LONG := side.2 ▸ by decide
  have eL : rawOf LL M = M.rawBasisLong := ite_eq_left side.1
  have eS : rawOf LS M = M.rawBasisShort := ite_eq_right nl
  have fL2 := fitL.reduce (qty := qty) (side.1 ▸ by decide) ((ite_eq_left side.1).trans (unred.1.trans eL.symm))
    ⟨hq.2.1, eL ▸ unred.2.2.1⟩ hq.1 cur
  have fS2 := fitS.reduce (qty := qty) (side.2 ▸ by decide) ((ite_eq_right nl).trans (unred.2.1.trans eS.symm))
    ⟨hq.2.2, eS ▸ unred.2.2.2⟩ hq.1 cur
  obtain ⟨t4, run4, st4, u4⟩ := bilateralReduceCore_fwd q hiL hiS cur qty u (room.mono (by omega)) hq.1
    ⟨hq.2.1, unred.2.2.1⟩ ⟨hq.2.2, unred.2.2.2⟩ ⟨unred.1, unred.2.1⟩ act fL2 fS2
  refine ExecOk.bind_of_eq run4 ?_
  have u4 : Duo d m pL pS iL iS s0 t4 D (bilatMkt M LL LS qty) (redHdr HL LL M cur qty) (redLeg HL LL M cur qty)
    (redHdr HS LS M cur qty) (redLeg HS LS M cur qty) := u4
  obtain ⟨t5, run5, -, a, ha, u5⟩ := applyExecSpread_fwd q.swap hiS hiL qty px u4.swap
    (StackStep.room_after (need := 8) (k := 80) (room.mono (by omega)) st4) spread pay
  refine ExecOk.bind_of_eq run5 ?_
  have u := u5.swap
  have c := u.cl
  have fLf := redLeg_facts HL LL M cur qty
  have fSf := redLeg_facts HS LS M cur qty
  obtain rfl : a = spreadOf qty px M.markPrice := ofNat_of ha
  have fin : ∃ b t, (do
      freeLegIfEmpty pL iL
      freeLegIfEmpty pS iS) t5 = .ok b t ∧ Reduced d m pL pS iL iS s0 t cur M HL LL HS LS qty px := by
    obtain ⟨t6, run6, rel6⟩ := freeLegIfEmpty_fwd q.l iL hiL t5
    have z6 := released rel6 u.ll (fLf.1 ▸ u0.ll ▸ hitL.1.1) (fLf.2.1.trans settled.2.1)
      (by rw [fLf.2.2.1, sub_eq_zero]) fLf.2.2.2
    have w6 : MemStackOr t5 t6 (inSpan (legPtrAt pL iL) Leg.size) := fun x hx => rel6.memory x fun k => hx (.inr k)
    obtain ⟨-, h6, -, m6⟩ := legSlotFrame q.l hiL (wholeLegWrites rel6.memory)
    have o6 := other_of q.s q.ls (fun _ k => .inr (.inr (leg_in_pfl q.l hiL k))) w6
    obtain ⟨t7, run7, rel7⟩ := freeLegIfEmpty_fwd q.s iS hiS t6
    have z7 := released rel7 ((o6.2 iS hiS).trans u.ls) (fSf.1 ▸ u0.ls ▸ hitS.1.1) (fSf.2.1.trans settled.2.2.2)
      (by rw [fSf.2.2.1, sub_eq_zero]) fSf.2.2.2
    have w7 : MemStackOr t6 t7 (inSpan (legPtrAt pS iS) Leg.size) := fun x hx => rel7.memory x fun k => hx (.inr k)
    obtain ⟨-, h7, -, m7⟩ := legSlotFrame q.s hiS (wholeLegWrites rel7.memory)
    have o7 := other_of q.l (spansDisjoint_symm q.ls) (fun _ k => .inr (.inr (leg_in_pfl q.s hiS k))) w7
    exact ⟨(), t7, (bind_ok_iff ..).mpr ⟨(), t6, run6, run7⟩, (u.w.weaken (wall2_sub q hiL hiS)).trans_same
      ((w6.weaken fun _ k => .inr (.inr (.inl (leg_in_pfl q.l hiL k)))).trans_same
        (w7.weaken fun _ k => .inr (.inr (.inr (leg_in_pfl q.s hiS k))))),
      m7.trans (m6.trans u.rm), (o7.2 iL hiL).trans z6, z7, o7.1.trans (h6.trans u.hl), h7.trans (o6.1.trans u.hs)⟩
  ks
  rw [show (bilatMkt M LL LS qty).markPrice = M.markPrice from rfl]
  by_cases hg : (px != 0 && px != M.markPrice) = true
  · obtain ⟨h0, hm⟩ : px ≠ 0 ∧ px ≠ M.markPrice := by simpa using hg
    rw [ite_eq_left hg]
    by_cases dir : px > M.markPrice
    · have ok := Eq.mp (ite_eq_left dir) (gate h0 hm)
      rw [ite_eq_left dir]
      exact ExecOk.bind_of_eq (payer_gate pS iS _ cur s0 _ (u.hs.trans (ite_eq_left dir))
        (ha ▸ (Eq.mp (ite_eq_left dir) pay).1) fS2.lock.2 (ha ▸ ok.2.1)
        ((congrArg Leg.side u.ls).trans (fSf.2.2.2 ok.1).1) ok.2.2 u.os) fin
    · have ok := Eq.mp (ite_eq_right dir) (gate h0 hm)
      rw [ite_eq_right dir]
      exact ExecOk.bind_of_eq (payer_gate pL iL _ cur s0 _ (u.hl.trans (ite_eq_right dir))
        (ha ▸ (Eq.mp (ite_eq_right dir) pay).1) fL2.lock.2 (ha ▸ ok.2.1)
        ((congrArg Leg.side u.ll).trans (fLf.2.2.2 ok.1).1) ok.2.2 u.ol) fin
  · rw [ite_eq_right hg]
    exact fin
section Headline
variable {c : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pL oL pS oS : Pubkey}
theorem core_dispatch_bilateral_reduce_close_exists {P : AgavePolicy}
    (S : LocalTxSetup c (tradeMetas dex mkt pL oL pS oS) signers ix pid) (signed : P.Signed signers)
    (funded : Funded c (tradeMetas dex mkt pL oL pS oS))
    (tag : byteArrayRead ix 0 = IxOp.trade) {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg}
    {iL iS : UInt64} (hiL : iL.toNat < 8) (hiS : iS.toNat < 8) (w : TradeWire S D M HL HS)
    (ll : Leg.read S.slots.sPre (legPtrAt (dat S 2) iL) = LL)
    (ls : Leg.read S.slots.sPre (legPtrAt (dat S 4) iS) = LS)
    (h : ReduceHyps (dat S 2) (dat S 4) iL iS (AccountView.keyPtr (ptr S 1)) S.slots.sPre c.slot M HL LL HS LS
      (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10)) :
    ∃ t mk', ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩, ⟨4, slot!⟩] t ∧
      (commitTx c (tradeMetas dex mkt pL oL pS oS) signers t).accts mkt = some mk' ∧
      Market.readBytes mk'.data = bilatMkt M LL LS (byteArrayReadU64 ix 2) ∧
      Reduced (dat S 0) (dat S 1) (dat S 2) (dat S 4) iL iS S.slots.sPre t c.slot M HL LL HS LS
        (byteArrayReadU64 ix 2) (byteArrayReadU64 ix 10) := by
  have z0 := Nat.le_of_eq w.size.1.symm
  have z1 := Nat.le_of_eq w.size.2.1.symm
  have z2 := Nat.le_of_eq w.size.2.2.1.symm
  have z4 := Nat.le_of_eq w.size.2.2.2.symm
  have dj := fun (i j : Fin (tradeMetas dex mkt pL oL pS oS).length) (ne : i ≠ j) (wi wj : UInt64)
      (hi : wi.toNat ≤ (S.slots.acct i).data.size) (hj : wj.toNat ≤ (S.slots.acct j).data.size) =>
    (u64_add_0 (dat S i.val) ▸ u64_add_0 (dat S j.val) ▸ S.dataDisjoint ne (oi := 0) (oj := 0) (wi := wi) (wj := wj)
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hi (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hj (Nat.le_add_right _ _))) :
      spansDisjoint (dat S i.val) wi (dat S j.val) wj)
  have pf (k : Fin (tradeMetas dex mkt pL oL pS oS).length) (n0 : ⟨0, slot!⟩ ≠ k) (n1 : ⟨1, slot!⟩ ≠ k)
      (hk : PflOff.size.toNat ≤ (S.slots.acct k).data.size) : PFrame (dat S 0) (dat S 1) (dat S k.val) :=
    ⟨(S.facts 0 slot!).spanValid (w := Dex.size) z0, (S.facts 1 slot!).spanValid (w := Market.size) z1,
      (S.facts k.val k.isLt).spanValid (w := PflOff.size) hk, dj ⟨0, slot!⟩ ⟨1, slot!⟩ (fun e => by cases e) _ _ z0 z1,
      dj ⟨0, slot!⟩ k n0 _ _ z0 hk, dj ⟨1, slot!⟩ k n1 _ _ z1 hk⟩
  have q : QFrame (dat S 0) (dat S 1) (dat S 2) (dat S 4) :=
    ⟨pf ⟨2, slot!⟩ (fun e => by cases e) (fun e => by cases e) z2,
      pf ⟨4, slot!⟩ (fun e => by cases e) (fun e => by cases e) z4,
      dj ⟨2, slot!⟩ ⟨4, slot!⟩ (fun e => by cases e) _ _ z2 z4⟩
  obtain ⟨t, run, cl⟩ := handleTrade_wire S w fun s args st => tradeCore_close_fwd q hiL hiS
    ⟨w.rd, w.rm, w.hl, ll, w.hs, ls, MemStackOr.refl _ _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ st rfl h
  have runD : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t :=
    ((dispatch_route S (w.ix.1 ▸ by decide)).trans (congrArg (route · ACC_MEM_LO S.slots.sPre) tag)).trans
      ((TypedTradeDslBridge.handleTradeDsl_iff_old S.bounds rfl).mpr run)
  have p : ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩, ⟨4, slot!⟩] t :=
    ⟨constructive_local_step S signed runD (cl.1.weaken fun x hx => hx.elim
      (S.dataFootprint (i := ⟨0, slot!⟩) (by simp) z0 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨1, slot!⟩) (by simp) z1 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨2, slot!⟩) (by simp) z2 x) (S.dataFootprint (i := ⟨4, slot!⟩) (by simp) z4 x))
      (by svm_slots_writable) funded, runD⟩
  obtain ⟨mk', found, read⟩ := p.readStruct (S.metaWritable ⟨1, slot!⟩ rfl) mkt (svm_codec Market) z1
  exact ⟨t, mk', p, found, read.trans cl.2.1, cl⟩
end Headline

/-! ## 4. Non-vacuity: a partial off-mark reduce on the concrete chain `wChain` -/
/-- Witness accounts: DEX, a market at mark `100` with two units of open interest per side and three active legs,
    and two portfolios (capital `5`) holding its leg in slot `0`: long with basis `raw`, short with basis `1`. -/
def wDex : ChainAcct := ⟨wk 10, wk 1, 1, wb 136 [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58)], false⟩
def wMkt : ChainAcct := ⟨wk 11, wk 1, 1, wb 464 [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (8, 7), (16, 10),
  (80, 100), (208, 2), (216, 2), (224, 2), (232, 2), (288, 3)], false⟩
def wPfl (key owner : UInt64) (side raw : UInt8) : ChainAcct := ⟨wk key, wk 1, 1, wb 976 [(0, 0x50), (1, 0x46),
  (2, 0x4C), (3, 0x4F), (24, 10), (56, owner.toUInt8), (88, 5), (144, 1), (145, side), (152, 7), (160, 11),
  (192, raw)], false⟩
def wChain : Chain := WitnessAuto.mkChain 1 [wDex, wMkt, wPfl 12 13 1 2, wPfl 14 15 2 1]
/-- `Trade`, mode `1`, `qty = 1`, `execPrice = 200` (off the mark `100`: the short side pays a spread of `1`). -/
def wIx : ByteArray := ⟨#[11, 1, 1, 0, 0, 0, 0, 0, 0, 0, 200, 0, 0, 0, 0, 0, 0, 0]⟩
def wMetas : List TxAccMeta := tradeMetas (wk 10) (wk 11) (wk 12) (wk 13) (wk 14) (wk 15)
/-- Records decoded from the witness accounts (leg slot `0`). -/
def wM : Market := Market.readBytes wMkt.data
def wH (a : ChainAcct) : PortfolioHeader := PortfolioHeader.readBytes a.data
def wL (a : ChainAcct) (j : Nat) : Leg := legLayout.readBytes (svm_codec Leg) a.data j
/-- The witness legs meet `SyncFits`. -/
theorem wFit (a : ChainAcct) (h : a = wPfl 12 13 1 2 ∨ a = wPfl 14 15 2 1) : SyncFits (wL a 0) wM (wH a) := by
  rcases h with rfl | rfl
  all_goals
    refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
    rcases hb with rfl | rfl
    all_goals decide +kernel
/-- **Non-vacuity.** Every premise of `core_dispatch_bilateral_reduce_close_exists` holds on `wChain` at an OFF-MARK
    price (`200` against mark `100`: the short side pays and passes its IM gate), a PARTIAL reduce (long basis `2`,
    `qty = 1`): the compiled dispatch runs, the long leg stays open, the paying short leg closes in full
    (`PayerOk`), and the COMMITTED market keeps one unit of long open interest and `2` of its `3` active legs. -/
theorem partial_witness :
    ∃ t mk', Core.dispatch ACC_MEM_LO (serializeTx wChain wMetas [wk 13, wk 15] wIx (wk 1)) = .ok () t ∧
      (commitTx wChain wMetas [wk 13, wk 15] t).accts (wk 11) = some mk' ∧
      (Market.readBytes mk'.data).oiLong = 1 ∧ (Market.readBytes mk'.data).activeLegs = 2 := by
  have S : LocalTxSetup wChain wMetas [wk 13, wk 15] wIx (wk 1) :=
    ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have f1 := S.facts 1 (by decide)
  have lgL : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 2))
      j) = wL (wPfl 12 13 1 2) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 2) j ▸
    S.readArray ⟨2, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel : legLayout.totalSize ≤ (wPfl 12 13 1 2).data.size) (by decide) hj
  have lgS : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (AccountView.dataPtr (S.slots.slotPtr 4))
      j) = wL (wPfl 14 15 2 1) j.toNat := fun j hj => legLayout_ptr (S.slots.dataPtr 4) j ▸
    S.readArray ⟨4, by decide⟩ legLayout (svm_codec Leg)
      (by decide +kernel : legLayout.totalSize ≤ (wPfl 14 15 2 1).data.size) (by decide) hj
  have w : TradeWire S (Dex.readBytes wDex.data) wM (wH (wPfl 12 13 1 2)) (wH (wPfl 14 15 2 1)) :=
    ⟨⟨by decide, by decide, by decide +kernel⟩, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel,
      (S.facts 0 (by decide)).readStruct (svm_codec Dex) (by decide +kernel : Dex.size.toNat ≤ wDex.data.size),
      f1.readStruct (svm_codec Market) (by decide +kernel : Market.size.toNat ≤ wMkt.data.size),
      (S.facts 2 (by decide)).readStruct (svm_codec PortfolioHeader)
        (by decide +kernel : PortfolioHeader.size.toNat ≤ (wPfl 12 13 1 2).data.size),
      (S.facts 4 (by decide)).readStruct (svm_codec PortfolioHeader)
        (by decide +kernel : PortfolioHeader.size.toNat ≤ (wPfl 14 15 2 1).data.size),
      by decide +kernel, by decide +kernel⟩
  have others : ∀ n : Fin 8, n.val ≠ 0 → (wL (wPfl 14 15 2 1) n.val).active = 0 := by decide +kernel
  have h : ReduceHyps (AccountView.dataPtr (S.slots.slotPtr 2)) (AccountView.dataPtr (S.slots.slotPtr 4)) 0 0
      (AccountView.keyPtr (S.slots.slotPtr 1)) S.slots.sPre 1 wM
      (wH (wPfl 12 13 1 2)) (wL (wPfl 12 13 1 2) 0) (wH (wPfl 14 15 2 1)) (wL (wPfl 14 15 2 1) 0)
      (byteArrayReadU64 wIx 2) (byteArrayReadU64 wIx 10) :=
    ⟨f1.keySpan, ⟨(show readPubkey _ _ = wk 11 from f1.key).trans
        (by decide +kernel : wk 11 = (wL (wPfl 12 13 1 2) 0).market),
        (by decide +kernel : (wL (wPfl 14 15 2 1) 0).market = wk 11).trans
          (by decide +kernel : wk 11 = (wL (wPfl 12 13 1 2) 0).market)⟩,
      .inl (by decide +kernel),
      ⟨show (Leg.read _ _).active ≠ 0 ∧ _ from (lgL 0 (by decide)).symm ▸ by decide +kernel,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      ⟨show (Leg.read _ _).active ≠ 0 ∧ _ from (lgS 0 (by decide)).symm ▸ by decide +kernel,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩,
      by decide +kernel, by decide +kernel, wFit _ (.inl rfl), wFit _ (.inr rfl), by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ => by
        rw [ite_eq_left (by decide +kernel : byteArrayReadU64 wIx 10 > wM.markPrice)]
        exact ⟨by decide +kernel, by decide +kernel, fun j hj ne => .inl ((congrArg Leg.active (lgS j hj)).trans
          (others ⟨j.toNat, hj⟩ fun e => ne (UInt64.toNat_inj.mp e)))⟩⟩
  have live : Funded wChain wMetas := by
    unfold Funded
    decide +kernel
  obtain ⟨t, mk', p, found, read, -⟩ := core_dispatch_bilateral_reduce_close_exists (P := witPolicy) S
    (fun _ _ => ⟨trivial, id⟩) live
    (by decide) (by decide) (by decide) w (lgL 0 (by decide)) (lgS 0 (by decide)) h
  exact ⟨t, mk', p.run, found, read ▸ by decide +kernel⟩

end Percolator.Verify.PromiseCoreKernelFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreKernelFwd."
