import LeanSVM.Verify.ExitViewAuto
/-
  Percolator.Verify.PromiseCoreCranksFwd
  Forward existence (G3) of the compiled Core leg cranks `Op 10` (`RefreshLeg`), `Op 13` (`ClearDeadLeg`) and
  `Op 17` (`ClaimResolved`), over ANY chain and `LocalTxSetup` of the three crank accounts (DEX, market, portfolio,
  all writable). Every premise is a fact about chain account bytes, the instruction bytes or the signer policy.
  Each conclusion is an `ExitStep` of `Core.dispatch` plus the records of the COMMITTED chain.

  ## 1. Shared crank kit
  * `CrankWire`: the premises of the common account prefix as facts about the CHAIN account bytes (owners, sizes,
    magics, DEX links, and leg slot `i` being the first active slot of the market). No premise mentions an
    `SvmState`.
  * `wire`: under `CrankWire` the serialized input has the typed layout (`PFrame`), decodes to the chain records
    (`Ctx`), finds slot `i`, and passes `unpack`, the owner and magic checks and both DEX-link checks (`Wired`).
  * `Post`, `Post.release`: the typed post-state of a run and its transport across `freeLegIfEmpty`.
  * `Post.exit`: a successful handler run with a `Post` is an `ExitStep` of `Core.dispatch`, and the COMMITTED
    chain decodes to the `Post` records (`Landed`).

  ## 2. `Op 13` (`ClearDeadLeg`)
  * `closeLong` / `closeShort`: `closeSingleLegSide` SUCCEEDS on a side with zero open interest, in an active or a
    wind-down market, and only moves the side's raw basis and ADL factor (`deadLong`, `deadShort`).
  * `op13_clearDeadLeg_constructive`: a settled OPEN leg (`side ≠ FLAT`, `rawBasis > 0`, `posPnl = 0`, `entryK` at
    the side index) whose side has zero open interest is cleared. `Core.dispatch` returns `.ok`, the transaction
    is an `ExitStep`, and on the COMMITTED chain the market is `clearedMkt` (one active leg fewer), the header
    has the leg's whole lock back in capital (`closedHdr`) and the leg slot is zeroed.
  Scope: the handler rejects a flat leg, so the leg is open. Its side must have ZERO open interest (`oiOf = 0`),
  in an active or a wind-down market. On an active market `closeSingleLegSide` admits `oiOf = 0` OR a zero
  `legCloseCap`, and only the `oiOf = 0` branch is proved. The zero-cap branch with open interest left, a wind-down
  side with open interest left, and an unsettled leg are NOT proved.

  ## 3. `Op 10` (`RefreshLeg`), `Op 17` (`ClaimResolved`) and witnesses
  * `op10_refreshLeg_constructive`: a settled leg (`posPnl = 0`, `entryK` at the side index when open) of an
    active or wind-down market is refreshed. The header margins are re-derived (`syncHdr`) and the committed leg
    is `released (syncLeg ...)`: a leg that is NOT releasable keeps `syncLeg` (`lastRefreshSlot = slot`, new
    margins), a releasable flat leg is zeroed.
    Scope: the ONE-byte instruction. The two-byte form (explicit flag `0`, bankrupt probe `2`) is NOT proved.
  * `op17_claimResolved_constructive`: a flat winner (`side = FLAT`, `rawBasis = 0`, `posPnl > 0`) of a resolved
    market is paid: `capital` gains exactly `resolvedPayout`, the committed leg is `released` of the leg with
    `posPnl := 0`. Scope (`ClaimFits`): the payout is funded and fits, and STRICTLY
    `L₀.posPnl.toNat < M₀.totalPosPnl.toNat`, so the aggregate `totalPosPnl` stays positive and the final dust
    sweep is a no-op. The claim with `posPnl = totalPosPnl` (which runs the sweep) is NOT proved.
  * `refresh_witness`, `clear_witness`, `claim_witness`: all premises hold together on concrete chains.
-/
import Percolator.Verify.PromiseCoreKernelFwd
import Percolator.Verify.PromiseCoreWindDownFwd
import Percolator.Verify.TypedRefreshDslBridge
import Percolator.Verify.ClaimResolvedFwdSpec
import Percolator.Verify.ClearDeadLegFwdSpec

namespace Percolator.Verify.PromiseCoreCranksFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ExecAuto Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps TxForward ConstructiveChainAuto ConstructiveExitAuto
open Percolator.Verify.PromiseCoreKernelFwd
open Percolator.Verify.TypedChainComposition (route)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (dispatch_route witPolicy wk wb)

/-! ## 1. Shared crank kit -/
/-- The private `checkDexMarketPortfolio` of `Percolator.Core.TradeAndLiqOps`, as a term and as an unfold step. -/
local elab "ta_priv% " id:ident : term => pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
  (`Percolator.Core.TradeAndLiqOps ++ id.getId)))
local elab "unfold_check" : tactic => Lean.Elab.Tactic.liftMetaTactic1 fun g => do
  return some (← Lean.Meta.unfoldTarget g (Lean.mkPrivateNameCore `Percolator.Core.TradeAndLiqOps
    `Percolator.Core.TradeAndLiqOps.checkDexMarketPortfolio))

/-- The accounts of a leg crank: DEX, market, portfolio, all writable. No signer is listed. -/
def crankMetas (dex mkt pfl : Pubkey) : List TxAccMeta := [⟨dex, true⟩, ⟨mkt, true⟩, ⟨pfl, true⟩]

/-! Wire syntax over the ambient keys `dex mkt pfl` and chain `ch`: a slot-bound proof and the account and data
pointers of slot `i`. -/
scoped macro "slot!" : term => `(by simp [crankMetas])
scoped notation "ptr" S:max i:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) i
scoped notation "dat" S:max i:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) i)

variable {ch : Chain} {signers : List Pubkey} {ix : ByteArray} {pid dex mkt pfl : Pubkey}

/-- Records decoded from the chain account bytes. -/
abbrev dexOf (ch : Chain) (k : Pubkey) : Dex := Dex.readBytes (ch.acctOrEmpty k).data
abbrev mktOf (ch : Chain) (k : Pubkey) : Market := Market.readBytes (ch.acctOrEmpty k).data
abbrev hdrOf (ch : Chain) (k : Pubkey) : PortfolioHeader := PortfolioHeader.readBytes (ch.acctOrEmpty k).data
abbrev legOf (ch : Chain) (k : Pubkey) (j : Nat) : Leg := legLayout.readBytes (svm_codec Leg) (ch.acctOrEmpty k).data j

/-- Chain premises of the crank prefix: the three accounts are program-owned with exact sizes and magics, the
    market and portfolio link to the DEX, and slot `i` is the FIRST active leg slot of this market (its stored
    market key is `mkt`). -/
structure CrankWire (ch : Chain) (pid dex mkt pfl : Pubkey) (i : UInt64) : Prop where
  own : ∀ k ∈ [dex, mkt, pfl], (ch.acctOrEmpty k).owner = pid
  size : (ch.acctOrEmpty dex).data.size = Dex.size.toNat ∧ (ch.acctOrEmpty mkt).data.size = Market.size.toNat ∧
    (ch.acctOrEmpty pfl).data.size = PflOff.size.toNat
  magic : (dexOf ch dex).magic = MAGIC_DEX ∧ (mktOf ch mkt).magic = MAGIC_MARKET ∧
    (hdrOf ch pfl).magic = MAGIC_PORTFOLIO
  link : (mktOf ch mkt).dex = dex ∧ (hdrOf ch pfl).dex = dex ∧ (legOf ch pfl i.toNat).market = mkt
  slot : i.toNat < 8
  hit : (legOf ch pfl i.toNat).active ≠ 0 ∧ (legOf ch pfl i.toNat).marketId = (mktOf ch mkt).marketId
  first : ∀ j < i.toNat, ¬ ((legOf ch pfl j).active ≠ 0 ∧ (legOf ch pfl j).marketId = (mktOf ch mkt).marketId)

/-- State-level facts of the serialized input derived from `CrankWire`: the typed layout, the decoded records,
    the leg lookup, the market key, the data sizes, and the four prefix steps as run equations. -/
structure Wired (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid) (i : UInt64) : Prop where
  pf : PFrame (dat S 0) (dat S 1) (dat S 2)
  ctx : Ctx S.slots.sPre S.slots.sPre (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) (dexOf ch dex)
    (mktOf ch mkt) (hdrOf ch pfl) (legOf ch pfl i.toNat)
  hit : LegMatch S.slots.sPre (dat S 2) (mktOf ch mkt).marketId i
  first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch S.slots.sPre (dat S 2) (mktOf ch mkt).marketId j
  key : SpanValid (AccountView.keyPtr (ptr S 1)) 32 ∧ readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 1)) = mkt
  fit : Dex.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size ∧ Market.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size ∧
    PflOff.size.toNat ≤ (S.slots.acct ⟨2, slot!⟩).data.size
  up : ∀ {β : Type} (f : _ → SolanaM β), (DexMarketPortfolioAccs.unpack ACC_MEM_LO >>= f) S.slots.sPre =
    f (ptr S 0, ptr S 1, ptr S 2, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre
  chk : ∀ {β : Type} (f : Unit → SolanaM β), ((ta_priv% checkDexMarketPortfolio) (ptr S 0) (ptr S 1) (ptr S 2)
    S.slots.progIdPtr >>= f) S.slots.sPre = f () S.slots.sPre
  rq1 : ∀ {β : Type} (f : Unit → SolanaM β), (Market.require_dex (dat S 1) (AccountView.keyPtr (ptr S 0))
    PErr.dexMismatch >>= f) S.slots.sPre = f () S.slots.sPre
  rq2 : ∀ {β : Type} (f : Unit → SolanaM β), (PortfolioHeader.require_dex (dat S 2) (AccountView.keyPtr (ptr S 0))
    PErr.dexMismatch >>= f) S.slots.sPre = f () S.slots.sPre

private theorem slotPrep {α : Type} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (j : Fin (crankMetas dex mkt pfl).length) (key : Pubkey) (a : S.slots.acct j = ch.acctOrEmpty key)
    (hw : (crankMetas dex mkt pfl)[j.val].isWritable = true)
    (own : (ch.acctOrEmpty key).owner = pid) {sz : UInt64} (hz : (ch.acctOrEmpty key).data.size = sz.toNat)
    (c : TypedStructCodec α) (hc : c.size.toNat ≤ sz.toNat) :
    S.slots.sPre.readU8 (ptr S j.val + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey S.slots.sPre (AccountView.ownerPtr (ptr S j.val)) = readPubkey S.slots.sPre S.slots.progIdPtr ∧
      sz.toNat ≤ (S.slots.acct j).data.size ∧ S.slots.sPre.readU64 (ptr S j.val + ABI.accDataLenOffset) = sz ∧
      c.read S.slots.sPre (dat S j.val) = c.readBytes (ch.acctOrEmpty key).data ∧ SpanValid (dat S j.val) sz :=
  have f := S.facts j.val j.isLt
  have z := (congrArg (·.data.size) a).trans hz
  have e := Nat.le_of_eq z.symm
  ⟨f.writable_ne (S.metaWritable j hw), f.owned ((congrArg ChainAcct.owner a).trans own), e,
    (f.dataLen.trans (congrArg UInt64.ofNat z)).trans (UInt64.ofNat_toNat ..),
    (f.readStruct c (Nat.le_trans hc e)).trans (congrArg c.readBytes (congrArg ChainAcct.data a)),
    f.spanValid (w := sz) e⟩

/-- `CrankWire` gives `Wired` on any `LocalTxSetup` of the three accounts. -/
theorem wire (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid) {i : UInt64}
    (w : CrankWire ch pid dex mkt pfl i) : Wired S i := by
  obtain ⟨own, size, magic, link, slot, hit, first⟩ := w
  have hp := fwd_unpack3 S.slots PErr.aliasedAccounts (Nat.le_refl 3) (fun _ _ => rfl)
  obtain ⟨w₀, o₀, e₀, l₀, rd, v₀⟩ := slotPrep S ⟨0, slot!⟩ dex (S.acct_eq ⟨0, slot!⟩ dex) rfl (own dex (by simp))
    size.1 (svm_codec Dex) (by decide)
  obtain ⟨w₁, o₁, e₁, l₁, rm, v₁⟩ := slotPrep S ⟨1, slot!⟩ mkt (S.acct_eq ⟨1, slot!⟩ mkt) rfl (own mkt (by simp))
    size.2.1 (svm_codec Market) (by decide)
  obtain ⟨w₂, o₂, e₂, l₂, rh, v₂⟩ := slotPrep S ⟨2, slot!⟩ pfl (S.acct_eq ⟨2, slot!⟩ pfl) rfl (own pfl (by simp))
    size.2.2 (svm_codec PortfolioHeader) (by decide)
  have tot := Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) e₂
  have lg : ∀ j : UInt64, j.toNat < 8 → Leg.read S.slots.sPre (legPtrAt (dat S 2) j) = legOf ch pfl j.toNat :=
    fun j hj => legLayout_ptr _ j ▸ (S.readArray ⟨2, slot!⟩ legLayout (svm_codec Leg) tot (by decide) hj).trans
      (congrArg (legLayout.readBytes (svm_codec Leg) · j.toNat) (congrArg ChainAcct.data (S.acct_eq ⟨2, slot!⟩ pfl)))
  have g₀ : S.slots.sPre.readU32 (dat S 0) = MAGIC_DEX := u64_add_0 (dat S 0) ▸ (congrArg Dex.magic rd).trans magic.1
  have g₁ : S.slots.sPre.readU32 (dat S 1) = MAGIC_MARKET :=
    u64_add_0 (dat S 1) ▸ (congrArg Market.magic rm).trans magic.2.1
  have g₂ : S.slots.sPre.readU32 (dat S 2) = MAGIC_PORTFOLIO :=
    u64_add_0 (dat S 2) ▸ (congrArg PortfolioHeader.magic rh).trans magic.2.2
  have chk : ∃ t, (ta_priv% checkDexMarketPortfolio) (ptr S 0) (ptr S 1) (ptr S 2) S.slots.progIdPtr
      S.slots.sPre = .ok () t ∧ t = S.slots.sPre := by
    unfold_check
    iterate 7 svm_fwd_step
  obtain ⟨_, chk, e⟩ := chk
  subst e
  have dj := fun (i j : Fin (crankMetas dex mkt pfl).length) (ne : i ≠ j) {wi wj : UInt64}
      (hi : wi.toNat ≤ (S.slots.acct i).data.size) (hj : wj.toNat ≤ (S.slots.acct j).data.size) =>
    (u64_add_0 (dat S i.val) ▸ u64_add_0 (dat S j.val) ▸ S.dataDisjoint ne (oi := 0) (oj := 0) (wi := wi) (wj := wj)
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hi (Nat.le_add_right _ _)))
      (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans hj (Nat.le_add_right _ _))) :
      spansDisjoint (dat S i.val) wi (dat S j.val) wj)
  exact ⟨⟨v₀, v₁, v₂, dj ⟨0, slot!⟩ ⟨1, slot!⟩ (fun e => by cases e) e₀ e₁,
      dj ⟨0, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) e₀ e₂, dj ⟨1, slot!⟩ ⟨2, slot!⟩ (fun e => by cases e) e₁ e₂⟩,
    ⟨rd, rm, rh, lg i slot, MemStackOr.refl _ _⟩, show (Leg.read _ _).active ≠ 0 ∧ _ from (lg i slot).symm ▸ hit,
    fun j hj h => first j.toNat hj ((lg j (by omega)).symm ▸ h), ⟨(S.facts 1 slot!).keySpan, (S.facts 1 slot!).key⟩,
    ⟨e₀, e₁, e₂⟩, fun _ => (bindRun (bindRun hp.run)).trans rfl, fun _ => bindRun chk,
    fun _ => bindRun ((Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans (link.1.trans (S.facts 0 slot!).key.symm), rfl⟩),
    fun _ => bindRun ((PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans (link.2.1.trans (S.facts 0 slot!).key.symm), rfl⟩)⟩

/-- Typed post-state of a crank run `s0 → t`: only the three account data spans (and the stack) are written, and
    the DEX, market, header and leg `i` decode to the given records. -/
structure Post (d m p i : UInt64) (s0 t : SvmState) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop where
  mem : MemStackOr s0 t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x ∨ inSpan p PflOff.size x)
  rd : Dex.read t d = D
  rm : Market.read t m = M
  rh : PortfolioHeader.read t p = H
  rl : Leg.read t (legPtrAt p i) = L
open Classical in
/-- The leg slot after `freeLegIfEmpty`: zeroed when releasable, else unchanged. -/
noncomputable def released (L : Leg) : Leg := if releasable L then zeroLeg else L
/-- The typed context of the kernel layer is a `Post`. -/
theorem Post.ofCtx {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 t : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 t d m p (legPtrAt p i) D M H L) : Post d m p i s0 t D M H L :=
  ⟨c.w.weaken fun _ => wall_sub pf hi, c.rd, c.rm, c.rh, c.rl⟩
/-- `freeLegIfEmpty` keeps a `Post`, replacing the leg by `released`. -/
theorem Post.release {d m p i : UInt64} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s t : SvmState} {D : Dex}
    {M : Market} {H : PortfolioHeader} {L : Leg} (q : Post d m p i s0 s D M H L) (rel : ReleaseEffect p i s t) :
    Post d m p i s0 t D M H (released L) := by
  obtain ⟨-, rh, rd, rm⟩ := legSlotFrame pf hi (wholeLegWrites rel.memory)
  have w : MemStackOr s t (inSpan (legPtrAt p i) Leg.size) := fun x hx => rel.memory x fun k => hx (.inr k)
  refine ⟨q.mem.trans_same (w.weaken fun _ k => .inr (.inr (leg_in_pfl pf hi k))), rd.trans q.rd, rm.trans q.rm,
    rh.trans q.rh, ?_⟩
  unfold released
  split
  · exact rel.clear (q.rl ▸ ‹_›)
  · exact (congrArg (Leg.read · _) (rel.keep (q.rl ▸ ‹_›))).trans q.rl
/-- The committed chain decodes to the given records. -/
def Landed (ch : Chain) (dex mkt pfl : Pubkey) (i : UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    Prop := dexOf ch dex = D ∧ mktOf ch mkt = M ∧ hdrOf ch pfl = H ∧ legOf ch pfl i.toNat = L
private theorem exitStruct {α : Type} {P : AgavePolicy}
    {S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid} {t : SvmState}
    (p : ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t)
    (j : Fin (crankMetas dex mkt pfl).length) (hw : (crankMetas dex mkt pfl)[j.val].isWritable = true)
    (key : Pubkey) (hk : S.slots.key j = key) (c : TypedStructCodec α)
    (hs : c.size.toNat ≤ (S.slots.acct j).data.size) {R : α} (hr : c.read t (dat S j.val) = R) :
    c.readBytes ((commitTx ch (crankMetas dex mkt pfl) signers t).acctOrEmpty key).data = R :=
  let ⟨_, l, r⟩ := p.readStruct (S.metaWritable j hw) key c hs hk
  (congrArg c.readBytes (congrArg ChainAcct.data (acctOrEmpty_of_lookup l))).trans (r.trans hr)
/-- **Exit.** A successful routed run with a `Post` is an `ExitStep` of compiled `Core.dispatch` on the three
    accounts, and the committed chain decodes to the `Post` records. -/
theorem Post.exit {P : AgavePolicy} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (funded : Funded ch (crankMetas dex mkt pfl))
    (signed : P.Signed signers) {i : UInt64} (hi : i.toNat < 8) (wd : Wired S i) (len : 0 < ix.size) {t : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (run : route (byteArrayRead ix 0) ACC_MEM_LO S.slots.sPre = .ok () t)
    (q : Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t D M H L) :
    ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      Landed (commitTx ch (crankMetas dex mkt pfl) signers t) dex mkt pfl i D M H L :=
  have runD := (dispatch_route S len).trans run
  have p : ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t :=
    ⟨constructive_local_step S signed runD (q.mem.weaken fun x hx => hx.elim
      (S.dataFootprint (i := ⟨0, slot!⟩) (by simp) wd.fit.1 x) fun hx => hx.elim
      (S.dataFootprint (i := ⟨1, slot!⟩) (by simp) wd.fit.2.1 x)
      (S.dataFootprint (i := ⟨2, slot!⟩) (by simp) wd.fit.2.2 x)) (by svm_slots_writable) funded, runD⟩
  let ⟨_, l₃, r₃⟩ := p.readArray (S.metaWritable ⟨2, slot!⟩ rfl) pfl legLayout (svm_codec Leg)
    (Nat.le_trans (show legLayout.totalSize ≤ PflOff.size.toNat by decide +kernel) wd.fit.2.2) (by decide)
  ⟨p, exitStruct p ⟨0, slot!⟩ rfl dex rfl (svm_codec Dex) wd.fit.1 q.rd,
    exitStruct p ⟨1, slot!⟩ rfl mkt rfl (svm_codec Market) wd.fit.2.1 q.rm,
    exitStruct p ⟨2, slot!⟩ rfl pfl rfl (svm_codec PortfolioHeader) (Nat.le_trans (by decide) wd.fit.2.2) q.rh,
    (congrArg (legLayout.readBytes (svm_codec Leg) · i.toNat)
      (congrArg ChainAcct.data (acctOrEmpty_of_lookup l₃))).trans
      ((r₃ i.toNat hi).trans ((congrArg (Leg.read t) (legLayout_ptr _ i)).trans q.rl))⟩

/-! ## 2. `Op 13` (`ClearDeadLeg`) -/
open LeanSVM.Verify.MathSpecs

variable {i : UInt64}

/-- ADL factor stored for a side whose open interest is zero: `ADL_ONE` once no raw basis is left, else `0`. -/
def deadAdl (r : UInt64) : UInt64 := if r = 0 then ADL_ONE else 0
/-- Market after a dead LONG / SHORT leg of raw basis `rawB` leaves its side. -/
def deadLong (M : Market) (rawB : UInt64) : Market :=
  { M with rawBasisLong := M.rawBasisLong - rawB, adlLong := deadAdl (M.rawBasisLong - rawB) }
def deadShort (M : Market) (rawB : UInt64) : Market :=
  { M with rawBasisShort := M.rawBasisShort - rawB, adlShort := deadAdl (M.rawBasisShort - rawB) }
/-- `legCloseCap` against zero open interest SUCCEEDS and writes only its own stack. -/
theorem cap0_fwd (rawB raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, legCloseCap rawB 0 raw s = .ok r t ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  have ⟨r, t, run⟩ : ∃ r t, legCloseCap rawB 0 raw s = .ok r t := by
    unfold legCloseCap
    split
    · exact ⟨_, _, rfl⟩
    split
    · exact ⟨_, _, rfl⟩
    rename_i nz _
    obtain ⟨q, t, h, -⟩ := mulDiv64_succeeds_full rawB 0 raw s (by simpa using nz) (by simp [floorMulDiv]) room
    exact ⟨q, t, h⟩
  exact ⟨r, t, run, (legCloseCap_spec room run).2.1, (legCloseCap_spec room run).2.2.1⟩
/-- `deriveAdlU64` at zero open interest SUCCEEDS with `deadAdl` and writes only its own stack. -/
theorem adl0_fwd (raw : UInt64) {s : SvmState} (room : StackRoom s 8) :
    ∃ r t, deriveAdlU64 0 raw s = .ok r t ∧ r = deadAdl raw ∧ StackStep s t 8 ∧ MemStackOr s t (fun _ => False) := by
  have ⟨r, t, run⟩ : ∃ r t, deriveAdlU64 0 raw s = .ok r t := by
    unfold deriveAdlU64
    split
    · exact ⟨_, _, rfl⟩
    rename_i nz
    obtain ⟨q, t, h, -⟩ := mulDiv64_succeeds_full ADL_ONE 0 raw s (fun e => nz (by simp [e]))
      (by simp [floorMulDiv]) room
    exact ⟨q, t, h⟩
  exact ⟨r, t, run, UInt64.toNat_inj.mp ((deriveAdlU64_spec room run).1.trans (by
    by_cases z : raw = 0
    all_goals simp [deadAdl, z, c_adl_one])), (deriveAdlU64_spec room run).2.2.1, (deriveAdlU64_spec room run).2.2.2.1⟩

private theorem mktUpd {d m p lp : Ptr} (f : Frame d m p lp) {s0 t u : SvmState} {D : Dex} {M K : Market}
    {H : PortfolioHeader} {L : Leg} {sp : FieldSpan} (c : Ctx s0 t d m p lp D M H L)
    (rw : Market.read u m = K ∧ StructMemWrites m [sp] t u) (fit : sp.off.toNat + sp.size.toNat ≤ Market.size.toNat)
    (mem : sp ∈ Market.fieldSpans) : Ctx s0 u d m p lp D K H L := c.wM f fit mem rw.1 rw.2

private theorem closeSide_fwd {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M N : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s 56)
    (oiOff rawOff adlOff rawB rawInit : UInt64) (wdn : Bool) (eo : s.readU64 (m + oiOff) = 0)
    (er : s.readU64 (m + rawOff) = rawInit) (le : rawB ≤ rawInit) (updAdl : Market → UInt64 → Market)
    (wOi : ∀ {t u : SvmState}, Ctx s0 t d m p lp D M H L → storeU64 m oiOff 0 t = .ok () u → Ctx s0 u d m p lp D M H L)
    (wRaw : ∀ {t u : SvmState}, Ctx s0 t d m p lp D M H L → storeU64 m rawOff (rawInit - rawB) t = .ok () u →
      Ctx s0 u d m p lp D N H L)
    (wAdl : ∀ {t u : SvmState}, Ctx s0 t d m p lp D N H L → storeU64 m adlOff (deadAdl (rawInit - rawB)) t = .ok () u →
      Ctx s0 u d m p lp D (updAdl N (deadAdl (rawInit - rawB))) H L) :
    ∃ b t, closeSingleLegSide m oiOff rawOff adlOff rawB wdn s = .ok b t ∧
      Ctx s0 t d m p lp D (updAdl N (deadAdl (rawInit - rawB))) H L ∧ StackRoom t 40 := by
  have tail : ∀ {t : SvmState}, Ctx s0 t d m p lp D M H L → StackRoom t 48 → ∃ b u, (storeU64 m rawOff (rawInit - rawB)
      >>= fun _ => deriveAdlU64 0 (rawInit - rawB) >>= fun a => storeU64 m adlOff a) t = .ok b u ∧
      Ctx s0 u d m p lp D (updAdl N (deadAdl (rawInit - rawB))) H L ∧ StackRoom u 40 := fun c' rm =>
    ExecOk.bind (P := fun _ u1 => Ctx s0 u1 d m p lp D N H L ∧ StackRoom u1 48)
      ⟨(), _, rfl, wRaw c' rfl, StackRoom.of_sp_eq rm (storeU64_sp rfl)⟩ fun _ _ ⟨c1, rm1⟩ =>
      ExecOk.bind (adl0_fwd _ (rm1.mono (by omega))) fun _ _ ⟨eA, stA, memA⟩ => ⟨(), _, rfl,
        wAdl (c1.stackOnly f memA) (eA ▸ rfl),
        StackRoom.of_sp_eq (StackStep.room_after (need := 40) (k := 8) (rm1.mono (by omega)) stA) (storeU64_sp rfl)⟩
  unfold closeSingleLegSide
  refine ExecOk.bind_of_eq (a := 0) (s' := s) (eo ▸ rfl) (ExecOk.bind_of_eq (a := rawInit) (s' := s) (er ▸ rfl) ?_)
  cases wdn
  · rw [ite_eq_left (by decide)]
    refine ExecOk.bind (cap0_fwd rawB _ (room.mono (by omega))) fun _ _ r1 =>
      ExecOk.bind_of_eq (require_succeeds _ _ _ (by simp))
        (ExecOk.bind_of_eq (checkedSub64_succeeds _ _ _ _ (UInt64.le_iff_toNat_le.mp le))
          (tail (c.stackOnly f r1.2) (StackStep.room_after (need := 48) (k := 8) room r1.1)))
  · rw [ite_eq_right (by decide)]
    refine ExecOk.bind_of_eq (checkedSub64_succeeds _ _ _ _ (UInt64.le_iff_toNat_le.mp le)) ?_
    simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
    refine ExecOk.bind_of_eq rfl (ExecOk.bind_of_eq (checkedSub64_succeeds _ _ _ _ (UInt64.le_refl 0))
      (ExecOk.bind (P := fun _ u => Ctx s0 u d m p lp D M H L ∧ StackRoom u 48)
        ⟨(), _, rfl, wOi c rfl, StackRoom.of_sp_eq (room.mono (by omega)) (storeU64_sp rfl)⟩ fun _ _ r => tail r.1 r.2))

/-- **`closeSingleLegSide`, forward, dead long side** (and `closeShort` for the short side). -/
theorem closeLong {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s 56) (rawB : UInt64)
    (wdn : Bool) (dead : M.oiLong = 0) (le : rawB ≤ M.rawBasisLong) :
    ∃ b t, closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wdn s = .ok b t ∧
      Ctx s0 t d m p lp D (deadLong M rawB) H L ∧ StackRoom t 40 :=
  closeSide_fwd f c room _ _ _ rawB M.rawBasisLong wdn
    (show s.readU64 (m + Market.oiLongOff) = 0 from (c.rm ▸ rfl : _ = M.oiLong).trans dead) (c.rm ▸ rfl) le
    (fun K a => { K with adlLong := a })
    (fun c h => mktUpd f c (dead ▸ c.rm ▸ Market.read_after_set_oiLong _ _ _ _ f.vm h) (by decide) (by decide))
    (fun c h => mktUpd f c (c.rm ▸ Market.read_after_set_rawBasisLong _ _ _ _ f.vm h) (by decide) (by decide))
    (fun c h => mktUpd f c (c.rm ▸ Market.read_after_set_adlLong _ _ _ _ f.vm h) (by decide) (by decide))
theorem closeShort {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (room : StackRoom s 56) (rawB : UInt64)
    (wdn : Bool) (dead : M.oiShort = 0) (le : rawB ≤ M.rawBasisShort) :
    ∃ b t, closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wdn s = .ok b t ∧
      Ctx s0 t d m p lp D (deadShort M rawB) H L ∧ StackRoom t 40 :=
  closeSide_fwd f c room _ _ _ rawB M.rawBasisShort wdn
    (show s.readU64 (m + Market.oiShortOff) = 0 from (c.rm ▸ rfl : _ = M.oiShort).trans dead) (c.rm ▸ rfl) le
    (fun K a => { K with adlShort := a })
    (fun c h => mktUpd f c (dead ▸ c.rm ▸ Market.read_after_set_oiShort _ _ _ _ f.vm h) (by decide) (by decide))
    (fun c h => mktUpd f c (c.rm ▸ Market.read_after_set_rawBasisShort _ _ _ _ f.vm h) (by decide) (by decide))
    (fun c h => mktUpd f c (c.rm ▸ Market.read_after_set_adlShort _ _ _ _ f.vm h) (by decide) (by decide))

/-- Market after `ClearDeadLeg` of leg `L` on its zero-OI side: the side loses the leg's raw basis, its ADL factor
    is re-derived, and one active leg is dropped. -/
def clearedMkt (M : Market) (L : Leg) : Market :=
  if L.side = SIDE_LONG then { deadLong M L.rawBasis with activeLegs := M.activeLegs - 1 }
  else { deadShort M L.rawBasis with activeLegs := M.activeLegs - 1 }
/-- A leg flattened in place. -/
def flatLeg (L : Leg) : Leg := { L with side := SIDE_FLAT, rawBasis := 0 }
/-- A zero margin target releases the whole lock into capital. -/
theorem lockRebal_zero (o c t : UInt64) : lockRebal o 0 c t = (0, c + o, t - o) := by
  by_cases h : o > 0
  · simp [lockRebal, h]
  · simp [lockRebal, u64_eq_zero_of_not_pos h]

private theorem crankClockLeg {β : Type} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    {i : UInt64} (wd : Wired S i)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx S.slots.sPre S.slots.sPre (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D M H L)
    (hit : LegMatch S.slots.sPre (dat S 2) M.marketId i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch S.slots.sPre (dat S 2) M.marketId j)
    (hi : i.toNat < 8) (lk : L.market = mkt) (room : StackRoom S.slots.sPre 256)
    (cont : UInt64 → UInt64 → SolanaM β) :
    ∃ t1, Ctx S.slots.sPre t1 (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D M H L ∧ StackRoom t1 216 ∧
      (Percolator.Core.Kernels.getClockSlot >>= fun cur => Market.get_marketId (dat S 1) >>= fun mid =>
        findLegLoop (dat S 2) mid 0 >>= fun s => SolanaM.require (s < MAX_LEGS) PErr.legNotFound >>= fun _ =>
        Leg.require_market (legPtrAt (dat S 2) s) (AccountView.keyPtr (ptr S 1)) PErr.marketMismatch >>=
        fun _ => cont cur s) S.slots.sPre = cont S.slots.sPre.slot i t1 := by
  obtain ⟨_, t1, cert, eqC, sp1⟩ := TxForward.fwd_getClockSlot _ (room.mono (by decide)) (stack_aligned S)
  have c1 := c.stackOnly (wd.pf.leg hi) cert.mem
  have kT : readPubkey t1 (AccountView.keyPtr (ptr S 1)) = mkt :=
    (DoStep.readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt wd.key.1.2) cert.mem fun x hx h => h.elim
      (fun lt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans wd.key.1.1 hx.1) lt)) id).trans wd.key.2
  have hClk : ∀ {γ : Type} (f : UInt64 → SolanaM γ),
      (Percolator.Core.Kernels.getClockSlot >>= f) S.slots.sPre = f S.slots.sPre.slot t1 :=
    fun _ => eqC ▸ bindRun (clock_eq cert.run)
  refine ⟨t1, c1, room_sub40 room sp1, ?_⟩
  rw [hClk, bindRun (rfl : Market.get_marketId (dat S 1) t1 = .ok _ t1),
    show t1.readU64 (dat S 1 + Market.marketIdOff) = M.marketId from congrArg Market.marketId c1.rm,
    bindRun (findLegLoop_fwd _ _ i _ hi ((legMatch_stack wd.pf cert.mem _ hi).mpr hit) fun j hj h =>
      first j hj ((legMatch_stack wd.pf cert.mem _ (by omega)).mp h)),
    bindRun (require_succeeds _ _ _ (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hi))),
    bindRun ((Leg.require_market_ok_iff ..).mpr ⟨(congrArg Leg.market c1.rl).trans (lk.trans kT.symm), rfl⟩)]

private theorem handleClearDeadLeg_eq (input : Ptr) : handleClearDeadLeg input =
    (do
      let (dex, mkt, pfl, ix, progId) ← DexMarketPortfolioAccs.unpack input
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
        let n ← LeanSVM.Input.numAccounts input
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
      freeLegIfEmpty fData slotIdx) := rfl

private theorem op13_close_and_sync {S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid}
    {i nM nI : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {t2 : SvmState}
    (wd : Wired S i) (hi : i.toNat < 8) (actv : L.active ≠ 0) (hit : LegMatch S.slots.sPre (dat S 2) M.marketId i)
    (first : ∀ j : UInt64, j.toNat < i.toNat → ¬ LegMatch S.slots.sPre (dat S 2) M.marketId j)
    (hLmid : L.marketId = M.marketId) (hM : nM.toNat = newMarginNat L M M.mmBps)
    (hI : nI.toNat = newMarginNat L M M.imBps)
    (settled1 : L.posPnl = 0) (dead : oiOf L M = 0) (raw : L.rawBasis ≤ rawOf L M) (act : 1 ≤ M.activeLegs.toNat)
    (c2 : Ctx S.slots.sPre t2 (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D M
      (syncHdr H L nM nI) (syncLeg H L M S.slots.sPre.slot nM nI))
    (room2 : StackRoom t2 176)
    (lock : (lockRebal L.lockedMm nM H.capital H.totalLockedMm).1.toNat ≤
        (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2.toNat ∧
      (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.1.toNat +
        (lockRebal L.lockedMm nM H.capital H.totalLockedMm).2.2.toNat < 2 ^ 64) :
    ExecOk
      (do
        Percolator.Core.Impl.clearDeadLegCloseHandler.run (SolanaM.pure M.status.toUInt64)
          ⟨LeanSVM.Verify.DslEvent.slot2 (ptr S 1) (ptr S 2), TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩
        syncLegMargins (dat S 1) (dat S 2) i S.slots.sPre.slot
        freeLegIfEmpty (dat S 2) i)
      t2 fun _ u =>
      ∃ nM' nI', nM'.toNat = newMarginNat L M M.mmBps ∧ nI'.toNat = newMarginNat L M M.imBps ∧
        Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre u D (clearedMkt M L)
          (closedHdr (syncHdr H L nM' nI') (syncLeg H L M ch.slot nM' nI')) zeroLeg := by
  have f := wd.pf.leg hi
  have _ := hit
  have hFind2 := ClearDeadLegDslSpec.findLegLoop_of_ctx wd.pf hi c2 actv hLmid first
  have hOi0 : (if (syncLeg H L M S.slots.sPre.slot nM nI).side = SIDE_LONG then M.oiLong else M.oiShort) = 0 := by
    simpa [syncLeg, oiOf] using dead
  have hRawLe : (syncLeg H L M S.slots.sPre.slot nM nI).rawBasis ≤
      (if (syncLeg H L M S.slots.sPre.slot nM nI).side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort) := by
    simpa [syncLeg, rawOf] using raw
  obtain ⟨tMid, runMid, stMid, cMid⟩ := ClearDeadLegFwdSpec.clearDeadLegClose_fwd
    (mkt := ptr S 1) (pfl := ptr S 2) (ix := TxBuilderAuto.ixSlice S.slots) (pid := S.slots.progIdPtr)
    (st := M.status) hi hFind2 f c2 (room2.mono (by decide)) hOi0 hRawLe (UInt64.le_iff_toNat_le.mpr act)
  refine ExecOk.bind_of_eq runMid ?_
  have room : StackRoom tMid 40 := (StackStep.room_after (need := 160) (k := 16) room2 stMid).mono (by decide)
  have c : Ctx S.slots.sPre tMid (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) D (clearedMkt M L)
      (syncHdr H L nM nI) (flatLeg (syncLeg H L M S.slots.sPre.slot nM nI)) := by
    let sL := syncLeg H L M S.slots.sPre.slot nM nI
    have hMEq : (if sL.side = SIDE_LONG then
        { M with
          oiLong := 0
          rawBasisLong := M.rawBasisLong - sL.rawBasis
          adlLong := if M.rawBasisLong - sL.rawBasis = 0 then ADL_ONE else 0
          activeLegs := M.activeLegs - 1 }
      else
        { M with
          oiShort := 0
          rawBasisShort := M.rawBasisShort - sL.rawBasis
          adlShort := if M.rawBasisShort - sL.rawBasis = 0 then ADL_ONE else 0
          activeLegs := M.activeLegs - 1 }) = clearedMkt M L := by
      by_cases hl : L.side = SIDE_LONG
      · have hOiL : M.oiLong = 0 := by simpa [oiOf, hl] using dead
        simp only [sL, syncLeg, hl, ↓reduceIte, clearedMkt, deadLong, deadAdl]
        cases M
        simp only [Market.mk.injEq, true_and, and_true] at hOiL ⊢
        exact hOiL.symm
      · have hOiS : M.oiShort = 0 := by simpa [oiOf, hl] using dead
        simp only [sL, syncLeg, hl, ↓reduceIte, clearedMkt, deadShort, deadAdl]
        cases M
        simp only [Market.mk.injEq, true_and, and_true] at hOiS ⊢
        exact hOiS.symm
    change Ctx _ _ _ _ _ _ _ (if sL.side = SIDE_LONG then _ else _) _ _ at cMid
    rw [hMEq] at cMid
    exact cMid
  have nm := fun (K : Market) (b : UInt64) => flat_margin (L := flatLeg (syncLeg H L M S.slots.sPre.slot nM nI)) rfl K b
  obtain ⟨t5, run5, nM', nI', -, hM', hI', c5, -⟩ := syncLegMargins_fwd wd.pf hi _ c room
    ⟨by simp [(nm _ 0).1], fun b _ => by simp [(nm _ 0).1, marginReqNat, adlDustNat],
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _),
      ltRead (congrArg (Nat.add _) (nm _ _).2) (UInt64.toNat_lt _), lock.1, lock.2⟩
  refine ExecOk.bind_of_eq run5 ?_
  obtain rfl : nM' = 0 := UInt64.toNat_inj.mp (hM'.trans (nm _ _).2)
  obtain rfl : nI' = 0 := UInt64.toNat_inj.mp (hI'.trans (nm _ _).2)
  obtain ⟨t6, run6, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi t5
  have q := (Post.ofCtx wd.pf hi c5).release wd.pf hi rel
  rw [released, ite_eq_left ⟨actv, rfl, rfl, settled1, by simp [syncLeg, lockRebal_zero]⟩] at q
  exact ⟨(), t6, run6, nM, nI, hM, hI, by simpa [syncHdr, syncLeg, flatLeg, lockRebal_zero, closedHdr] using q⟩

/-- **Op 13, forward.** On any chain where slot `i` holds a settled open leg of the market and that leg's side has
    zero open interest, compiled `Core.dispatch` succeeds on a `ClearDeadLeg` transaction (no signer needed), the
    transaction is an `ExitStep`, and the committed chain has the market `clearedMkt`, the leg's lock released
    into capital (`closedHdr` of the refreshed header and leg) and the leg slot zeroed. -/
theorem op13_clearDeadLeg_constructive {P : AgavePolicy} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (funded : Funded ch (crankMetas dex mkt pfl))
    (signed : P.Signed signers) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.clearDeadLeg)
    (w : CrankWire ch pid dex mkt pfl i)
    (status : (mktOf ch mkt).status = STATUS_ACTIVE ∨ (mktOf ch mkt).status = STATUS_WINDDOWN)
    (fit : SyncFits (legOf ch pfl i.toNat) (mktOf ch mkt) (hdrOf ch pfl))
    (opn : (legOf ch pfl i.toNat).side ≠ SIDE_FLAT ∧ 0 < (legOf ch pfl i.toNat).rawBasis)
    (settled : (legOf ch pfl i.toNat).posPnl = 0 ∧
      (legOf ch pfl i.toNat).entryK = kSideOf (mktOf ch mkt) (legOf ch pfl i.toNat).side)
    (dead : oiOf (legOf ch pfl i.toNat) (mktOf ch mkt) = 0)
    (raw : (legOf ch pfl i.toNat).rawBasis ≤ rawOf (legOf ch pfl i.toNat) (mktOf ch mkt))
    (act : 1 ≤ (mktOf ch mkt).activeLegs.toNat) :
    ∃ t nM nI, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Landed (commitTx ch (crankMetas dex mkt pfl) signers t) dex mkt pfl i (dexOf ch dex)
        (clearedMkt (mktOf ch mkt) (legOf ch pfl i.toNat))
        (closedHdr (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
          (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) zeroLeg := by
  have wd := wire S w
  have hi := w.slot
  have f := wd.pf.leg hi
  suffices h : ∃ b t, handleClearDeadLeg ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ nM nI,
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t (dexOf ch dex)
        (clearedMkt (mktOf ch mkt) (legOf ch pfl i.toNat))
        (closedHdr (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
          (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) zeroLeg by
    obtain ⟨⟨⟩, t, run, nM, nI, hM, hI, q⟩ := h
    have e := q.exit S funded signed hi wd tag.1 ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans run)
    exact ⟨t, nM, nI, e.1, hM, hI, e.2⟩
  have lk := w.link.2.2
  have actv := w.hit.1
  have hLmid := w.hit.2
  have c := wd.ctx
  have hit := wd.hit
  have first := wd.first
  have room := S.room (k := 256) (by decide)
  obtain ⟨v, sp0⟩ : ∃ v, S.slots.sPre.stackSp = v := ⟨_, rfl⟩
  rw [handleClearDeadLeg_eq]
  simp only [wd.up, wd.chk, wd.rq1, wd.rq2]
  generalize legOf ch pfl i.toNat = L at *
  generalize mktOf ch mkt = M at *
  generalize hdrOf ch pfl = H at *
  generalize dexOf ch dex = D at *
  kt
  ktr (by simpa using status)
  obtain ⟨t1, c, room, eq⟩ := crankClockLeg S wd c hit first hi lk room _
  rw [eq]
  obtain ⟨v, sp0⟩ : ∃ v, t1.stackSp = v := ⟨_, rfl⟩
  kt
  kt
  ktr (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr opn.1, decide_eq_true opn.2⟩)
  obtain ⟨t2, run2, nM, nI, st2, hM, hI, c2, lf⟩ := settleAndRefreshLeg_fwd wd.pf hi _ true c (room.mono (by omega))
    fit (fun _ _ => settled.2) settled.1
  refine ExecOk.bind_of_eq run2 ?_
  rw [ite_eq_right (by decide)]
  have room2 := StackStep.room_after (need := 176) (k := 40) room st2
  have lock := lock_ok lf fit.2.2.2.2.1 fit.2.2.2.2.2
  exact op13_close_and_sync wd hi actv hit first hLmid hM hI settled.1 dead raw act c2 room2 lock

/-! ## 3. `Op 10` (`RefreshLeg`), `Op 17` (`ClaimResolved`) and witnesses -/
open Percolator.Verify.AbstractTradeAndLiqSpecs (resolvedPayout)

/-- **Op 10, forward.** On any chain where slot `i` holds a settled leg of an active or wind-down market, compiled
    `Core.dispatch` succeeds on a one-byte `RefreshLeg` transaction (no signer needed), the transaction is an
    `ExitStep`, and the committed chain has the header margins re-derived and the leg equal to
    `released (syncLeg ...)`: a non-releasable leg is stamped with `lastRefreshSlot := ch.slot` and the new
    margins, a releasable flat leg is zeroed. -/
theorem op10_refreshLeg_constructive {P : AgavePolicy} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (funded : Funded ch (crankMetas dex mkt pfl))
    (signed : P.Signed signers) (tag : ix.size = 1 ∧ byteArrayRead ix 0 = IxOp.refreshLeg)
    (w : CrankWire ch pid dex mkt pfl i)
    (status : (mktOf ch mkt).status = STATUS_ACTIVE ∨ (mktOf ch mkt).status = STATUS_WINDDOWN)
    (fit : SyncFits (legOf ch pfl i.toNat) (mktOf ch mkt) (hdrOf ch pfl))
    (settled : (legOf ch pfl i.toNat).posPnl = 0 ∧
      ((legOf ch pfl i.toNat).side ≠ SIDE_FLAT → 0 < (legOf ch pfl i.toNat).rawBasis.toNat →
        (legOf ch pfl i.toNat).entryK = kSideOf (mktOf ch mkt) (legOf ch pfl i.toNat).side)) :
    ∃ t nM nI, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Landed (commitTx ch (crankMetas dex mkt pfl) signers t) dex mkt pfl i (dexOf ch dex) (mktOf ch mkt)
        (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
        (released (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) := by
  have wd := wire S w
  have hi := w.slot
  suffices h : ∃ b t, handleRefreshLeg ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ nM nI,
      nM.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).mmBps ∧
      nI.toNat = newMarginNat (legOf ch pfl i.toNat) (mktOf ch mkt) (mktOf ch mkt).imBps ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t (dexOf ch dex) (mktOf ch mkt)
        (syncHdr (hdrOf ch pfl) (legOf ch pfl i.toNat) nM nI)
        (released (syncLeg (hdrOf ch pfl) (legOf ch pfl i.toNat) (mktOf ch mkt) ch.slot nM nI)) by
    obtain ⟨⟨⟩, t, run, nM, nI, hM, hI, q⟩ := h
    have e := q.exit S funded signed hi wd (tag.1 ▸ Nat.one_pos)
      ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans
        ((TypedRefreshDslBridge.handleRefreshLegDsl_iff_old S.bounds (tag.1 ▸ Nat.le_refl 1) rfl rfl).mpr run))
    exact ⟨t, nM, nI, e.1, hM, hI, e.2⟩
  have c := wd.ctx
  have room := S.room (k := 256) (by decide)
  obtain ⟨v, sp0⟩ : ∃ v, S.slots.sPre.stackSp = v := ⟨_, rfl⟩
  unfold handleRefreshLeg
  simp only [wd.up, wd.chk, wd.rq1, wd.rq2]
  kt
  ktr (by simpa using status)
  obtain ⟨t1, c, room, eq⟩ := crankClockLeg S wd c wd.hit wd.first hi w.link.2.2 room _
  rw [eq, ite_eq_right fun h => absurd (UInt64.le_iff_toNat_le.mp h) (by simp [S.ixLen, tag.1])]
  refine ExecOk.bind_of_eq rfl ?_
  rw [ite_eq_right (by decide)]
  refine ExecOk.bind_of_eq (require_succeeds _ _ _ (by decide)) ?_
  obtain ⟨t2, run2, nM, nI, -, hM, hI, c2, -⟩ := settleAndRefreshLeg_fwd wd.pf hi _ false c (room.mono (by omega))
    fit settled.2 settled.1
  refine ExecOk.bind_of_eq run2 ?_
  obtain ⟨t3, run3, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi t2
  exact ⟨(), t3, run3, nM, nI, hM, hI, (Post.ofCtx wd.pf hi c2).release wd.pf hi rel⟩

/-- No-wrap and funding premises of a claim: the payout is covered by the market pool and the DEX residual, both
    capital totals fit, and `L.posPnl.toNat < M.totalPosPnl.toNat` (strict), which leaves the aggregate
    `totalPosPnl` positive after this claim so the final dust sweep is a no-op. -/
def ClaimFits (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Prop :=
  resolvedPayout M L ≤ M.realizedPool.toNat ∧ resolvedPayout M L ≤ D.totalResidual.toNat ∧
  H.capital.toNat + resolvedPayout M L < 2 ^ 64 ∧ D.totalCapital.toNat + resolvedPayout M L < 2 ^ 64 ∧
  L.posPnl.toNat < M.totalPosPnl.toNat
/-- DEX and market after a claim paying `pay` to leg `L`. -/
def claimDex (D : Dex) (pay : UInt64) : Dex :=
  { D with totalResidual := D.totalResidual - pay, totalCapital := D.totalCapital + pay }
def claimMkt (M : Market) (L : Leg) (pay : UInt64) : Market :=
  { M with realizedPool := M.realizedPool - pay, totalPosPnl := M.totalPosPnl - L.posPnl }

/-- **Op 17, forward.** On any chain where slot `i` holds a flat winning leg of a resolved market, compiled
    `Core.dispatch` succeeds on a `ClaimResolved` transaction (no signer needed), the transaction is an
    `ExitStep`, and the committed chain has `capital` credited with exactly `resolvedPayout`, the pool, residual
    and pending-PnL totals debited, and the leg `released` with `posPnl := 0`. `ClaimFits` requires the strict
    `L₀.posPnl.toNat < M₀.totalPosPnl.toNat`, so `totalPosPnl` stays positive and the dust sweep is a no-op. -/
theorem op17_claimResolved_constructive {P : AgavePolicy} (S : LocalTxSetup ch (crankMetas dex mkt pfl) signers ix pid)
    (funded : Funded ch (crankMetas dex mkt pfl))
    (signed : P.Signed signers) (tag : 0 < ix.size ∧ byteArrayRead ix 0 = IxOp.claimResolved)
    (w : CrankWire ch pid dex mkt pfl i) (resolved : (mktOf ch mkt).status = STATUS_RESOLVED)
    (flat : (legOf ch pfl i.toNat).side = SIDE_FLAT ∧ (legOf ch pfl i.toNat).rawBasis = 0)
    (_win : 0 < (legOf ch pfl i.toNat).posPnl)
    (fits : ClaimFits (dexOf ch dex) (mktOf ch mkt) (hdrOf ch pfl) (legOf ch pfl i.toNat)) :
    ∃ t pay, ExitStep P pid Core.dispatch S [⟨0, slot!⟩, ⟨1, slot!⟩, ⟨2, slot!⟩] t ∧
      pay.toNat = resolvedPayout (mktOf ch mkt) (legOf ch pfl i.toNat) ∧
      Landed (commitTx ch (crankMetas dex mkt pfl) signers t) dex mkt pfl i
        (claimDex (dexOf ch dex) pay) (claimMkt (mktOf ch mkt) (legOf ch pfl i.toNat) pay)
        { hdrOf ch pfl with capital := (hdrOf ch pfl).capital + pay }
        (released { legOf ch pfl i.toNat with posPnl := 0 }) := by
  have wd := wire S w
  have hi := w.slot
  suffices h : ∃ b t, handleClaimResolved ACC_MEM_LO S.slots.sPre = .ok b t ∧ ∃ pay : UInt64,
      pay.toNat = resolvedPayout (mktOf ch mkt) (legOf ch pfl i.toNat) ∧
      Post (dat S 0) (dat S 1) (dat S 2) i S.slots.sPre t
        (claimDex (dexOf ch dex) pay) (claimMkt (mktOf ch mkt) (legOf ch pfl i.toNat) pay)
        { hdrOf ch pfl with capital := (hdrOf ch pfl).capital + pay }
        (released { legOf ch pfl i.toNat with posPnl := 0 }) by
    obtain ⟨⟨⟩, t, run, pay, hp, q⟩ := h
    have e := q.exit S funded signed hi wd tag.1 ((congrArg (route · ACC_MEM_LO S.slots.sPre) tag.2).trans run)
    exact ⟨t, pay, e.1, hp, e.2⟩
  obtain ⟨fPool, fRes, fCap, fTot, more⟩ := fits
  have hDef : handleClaimResolved ACC_MEM_LO S.slots.sPre =
      (do
        let (dA, mA, pA, ixS, pId) ← LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts
        Core.Impl.claimPayoutHandler.run (SolanaM.pure 0) ⟨LeanSVM.Verify.DslEvent.slot3 dA mA pA, ixS, pId⟩
        let mid ← Market.get_marketId (AccountView.dataPtr mA)
        let slotIdx ← findLegLoop (AccountView.dataPtr pA) mid 0
        freeLegIfEmpty (AccountView.dataPtr pA) slotIdx
        sweepResolvedDust (AccountView.dataPtr dA) (AccountView.dataPtr mA)) S.slots.sPre := rfl
  rw [hDef]
  have hUp : ∀ {β : Type} (f : _ → SolanaM β), (LeanSVM.Verify.unpack3 ACC_MEM_LO PErr.aliasedAccounts >>= f)
      S.slots.sPre = f (ptr S 0, ptr S 1, ptr S 2, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre :=
    fun f => by simpa [DexMarketPortfolioAccs.unpack] using wd.up f
  rw [hUp]
  obtain ⟨w₀, o₀, _, l₀, rd, _⟩ := slotPrep S ⟨0, slot!⟩ dex (S.acct_eq ⟨0, slot!⟩ dex) rfl (w.own dex (by simp))
    w.size.1 (svm_codec Dex) (by decide)
  obtain ⟨w₁, o₁, _, l₁, rm, _⟩ := slotPrep S ⟨1, slot!⟩ mkt (S.acct_eq ⟨1, slot!⟩ mkt) rfl (w.own mkt (by simp))
    w.size.2.1 (svm_codec Market) (by decide)
  obtain ⟨w₂, o₂, _, l₂, rh, _⟩ := slotPrep S ⟨2, slot!⟩ pfl (S.acct_eq ⟨2, slot!⟩ pfl) rfl (w.own pfl (by simp))
    w.size.2.2 (svm_codec PortfolioHeader) (by decide)
  have hNe01 : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 1)) := by
    change accKey S.slots.sPre (ptr S 0) ≠ accKey S.slots.sPre (ptr S 1)
    rw [(S.facts 0 slot!).key, (S.facts 1 slot!).key]
    have hnd := S.keys
    simp [crankMetas] at hnd
    exact hnd.1.1
  have hNe02 : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) := by
    change accKey S.slots.sPre (ptr S 0) ≠ accKey S.slots.sPre (ptr S 2)
    rw [(S.facts 0 slot!).key, (S.facts 2 slot!).key]
    have hnd := S.keys
    simp [crankMetas] at hnd
    exact hnd.1.2
  have hNe12 : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 1)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) := by
    change accKey S.slots.sPre (ptr S 1) ≠ accKey S.slots.sPre (ptr S 2)
    rw [(S.facts 1 slot!).key, (S.facts 2 slot!).key]
    have hnd := S.keys
    simp [crankMetas] at hnd
    exact hnd.2
  have hIx1 : 1 ≤ (TxBuilderAuto.ixSlice S.slots).len.toNat := by
    have hSz := tag.1
    have hB := S.bounds.2.2
    have hLt : ix.size < 2 ^ 64 := by omega
    change 1 ≤ (UInt64.ofNat ix.size).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
    exact hSz
  have hRm : Market.read S.slots.sPre (dat S 1) = mktOf ch mkt := wd.ctx.rm
  have hRd : Dex.read S.slots.sPre (dat S 0) = dexOf ch dex := wd.ctx.rd
  have hRh : PortfolioHeader.read S.slots.sPre (dat S 2) = hdrOf ch pfl := wd.ctx.rh
  have hRl : Leg.read S.slots.sPre (legPtrAt (dat S 2) i) = legOf ch pfl i.toNat := wd.ctx.rl
  have hFind0 : findLegLoop (dat S 2) (Market.read S.slots.sPre (dat S 1)).marketId 0 S.slots.sPre =
      .ok i S.slots.sPre := by
    rw [hRm]
    exact findLegLoop_fwd _ _ i _ hi wd.hit wd.first
  have hRP : (if (Market.read S.slots.sPre (dat S 1)).resolvedDen = 0 then 0
      else (Leg.read S.slots.sPre (legPtrAt (dat S 2) i)).posPnl.toNat *
        (Market.read S.slots.sPre (dat S 1)).resolvedNum.toNat /
        (Market.read S.slots.sPre (dat S 1)).resolvedDen.toNat) =
      resolvedPayout (mktOf ch mkt) (legOf ch pfl i.toNat) := by
    rw [hRm, hRl]
    by_cases hDen0 : (mktOf ch mkt).resolvedDen = 0
    · simp [resolvedPayout, hDen0]
    · simp [resolvedPayout, hDen0]
  obtain ⟨pay, sMid, hPayRun, hPayNat, cMid, hFind2⟩ :=
    ClaimResolvedFwdSpec.claimPayout_run_forward
      hIx1 w₀ w₁ w₂ o₀ o₁ o₂ l₀ l₁ l₂
      (hRd.symm ▸ w.magic.1) (hRm.symm ▸ w.magic.2.1) (hRh.symm ▸ w.magic.2.2)
      hNe01 hNe02 hNe12
      ((congrArg Market.dex hRm).trans (w.link.1.trans (S.facts 0 slot!).key.symm))
      ((congrArg PortfolioHeader.dex hRh).trans (w.link.2.1.trans (S.facts 0 slot!).key.symm))
      ((congrArg Market.status hRm).trans resolved) hi hFind0
      ((congrArg Leg.market hRl).trans (w.link.2.2.trans wd.key.2.symm))
      ((congrArg Leg.side hRl).trans flat.1)
      ((congrArg Leg.rawBasis hRl).trans flat.2)
      (by
        rw [hRP, hRm]
        exact fPool)
      (by
        rw [hRP, hRd]
        exact fRes)
      (by
        rw [hRP, hRh]
        exact fCap)
      (by
        rw [hRP, hRd]
        exact fTot)
      (by
        rw [hRl, hRm]
        exact Nat.le_of_lt more)
      wd.pf (S.room (k := 8) (by decide))
  refine ExecOk.bind_of_eq hPayRun ?_
  have hMidEq : Market.get_marketId (dat S 1) sMid = .ok (mktOf ch mkt).marketId sMid := by
    change SvmStep.ok (Market.read sMid (dat S 1)).marketId sMid = _
    rw [cMid.rm, hRm]
  refine ExecOk.bind_of_eq hMidEq ?_
  have hFind2' : findLegLoop (dat S 2) (mktOf ch mkt).marketId 0 sMid = .ok i sMid := by
    rw [hRm] at hFind2
    exact hFind2
  refine ExecOk.bind_of_eq hFind2' ?_
  obtain ⟨t3, run3, rel⟩ := freeLegIfEmpty_fwd wd.pf i hi sMid
  refine ExecOk.bind_of_eq run3 ?_
  have cMid' : Ctx S.slots.sPre sMid (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i)
      (claimDex (dexOf ch dex) pay) (claimMkt (mktOf ch mkt) (legOf ch pfl i.toNat) pay)
      { hdrOf ch pfl with capital := (hdrOf ch pfl).capital + pay }
      { legOf ch pfl i.toNat with posPnl := 0 } := by
    simpa only [wd.ctx.rd, wd.ctx.rm, wd.ctx.rh, wd.ctx.rl, claimDex, claimMkt] using cMid
  have q := (Post.ofCtx wd.pf hi cMid').release wd.pf hi rel
  have nz : ¬ (((mktOf ch mkt).totalPosPnl - (legOf ch pfl i.toNat).posPnl == 0) = true) := fun e => absurd
    (congrArg UInt64.toNat (beq_iff_eq.mp e)) (by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt more))]
      exact Nat.sub_ne_zero_of_lt more)
  have c : Ctx t3 t3 (dat S 0) (dat S 1) (dat S 2) (legPtrAt (dat S 2) i) _ _ _ _ := Ctx.init
  have nz' : ¬ ((claimMkt (mktOf ch mkt) (legOf ch pfl i.toNat) pay).totalPosPnl == 0) = true := nz
  unfold sweepResolvedDust
  ks
  rw [q.rm, ite_eq_right nz']
  exact ⟨(), _, rfl, pay, hPayNat.trans hRP, q⟩

/-! ## Non-vacuity: concrete chains on which the three cranks run -/
/-- Witness accounts: a DEX with residual `10`, market `7` in status `st` (mark `100`, pool `10`, pending winner
    PnL `10`, long side with raw basis `1` and no open interest, payout ratio `1/1`, one active leg), and a portfolio
    whose slot `0` holds that market's leg with the given side, raw basis and positive PnL. -/
def wDex : ChainAcct := ⟨wk 10, wk 1, 1, wb 136 [(0, 0x50), (1, 0x44), (2, 0x45), (3, 0x58), (112, 10)], false⟩
def wMkt (st : UInt8) : ChainAcct := ⟨wk 11, wk 1, 1, wb 464 [(0, 0x4D), (1, 0x4B), (2, 0x54), (3, 0x50), (4, st),
  (8, 7), (16, 10), (80, 100), (176, 10), (192, 10), (224, 1), (272, 1), (280, 1), (288, 1)], false⟩
def wPfl (side raw pnl : UInt8) : ChainAcct := ⟨wk 12, wk 1, 1, wb 976 [(0, 0x50), (1, 0x46), (2, 0x4C), (3, 0x4F),
  (24, 10), (144, 1), (145, side), (152, 7), (160, 11), (192, raw), (208, pnl)], false⟩
def wChain (m p : ChainAcct) : Chain := WitnessAuto.mkChain 1 [wDex, m, p]
/-- An active market with an open long leg on its dead side, and the resolved market with a flat winner. -/
abbrev wLive : Chain := wChain (wMkt 0) (wPfl 1 1 0)
abbrev wDone : Chain := wChain (wMkt 2) (wPfl 0 0 4)
local macro "wWire!" : term =>
  `(⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel,
    fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
local macro "wSetup!" : term => `(⟨by decide +kernel, by decide, by decide, by decide +kernel⟩)
private theorem witSigned : witPolicy.Signed [] := fun _ _ => ⟨trivial, id⟩
/-- The witness chains meet the crank premises. -/
theorem wLive_wire : CrankWire wLive (wk 1) (wk 10) (wk 11) (wk 12) 0 := wWire!
theorem wDone_wire : CrankWire wDone (wk 1) (wk 10) (wk 11) (wk 12) 0 := wWire!
theorem wLive_fit : SyncFits (legOf wLive (wk 12) 0) (mktOf wLive (wk 11)) (hdrOf wLive (wk 12)) := by
  refine ⟨by decide +kernel, fun b hb => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rcases hb with rfl | rfl
  all_goals decide +kernel
/-- **Non-vacuity.** `RefreshLeg` and `ClearDeadLeg` both run on `wLive`. `ClaimResolved` runs on `wDone` and the
    committed portfolio capital is exactly the payout `4`. -/
theorem refresh_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wLive
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[10]⟩ (wk 1)) = .ok () t :=
  let ⟨t, _, _, p, _⟩ := op10_refreshLeg_constructive (P := witPolicy) (ch := wLive) (ix := ⟨#[10]⟩) wSetup!
    (by
      unfold Funded
      decide +kernel) witSigned
    ⟨rfl, rfl⟩ wLive_wire (.inl (by decide +kernel)) wLive_fit ⟨by decide +kernel, fun _ _ => by decide +kernel⟩
  ⟨t, p.run⟩
theorem clear_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wLive
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[13]⟩ (wk 1)) = .ok () t :=
  let ⟨t, _, _, p, _⟩ := op13_clearDeadLeg_constructive (P := witPolicy) (ch := wLive) (ix := ⟨#[13]⟩) wSetup!
    (by
      unfold Funded
      decide +kernel) witSigned
    ⟨by decide, rfl⟩ wLive_wire (.inl (by decide +kernel)) wLive_fit (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  ⟨t, p.run⟩
theorem claim_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wDone
    (crankMetas (wk 10) (wk 11) (wk 12)) [] ⟨#[17]⟩ (wk 1)) = .ok () t ∧
    (hdrOf (commitTx wDone (crankMetas (wk 10) (wk 11) (wk 12)) [] t) (wk 12)).capital = 4 := by
  obtain ⟨t, pay, p, hp, -, -, hH, -⟩ := op17_claimResolved_constructive (P := witPolicy) (ch := wDone) (ix := ⟨#[17]⟩)
    wSetup!
    (by
      unfold Funded
      decide +kernel) witSigned ⟨by decide, rfl⟩ wDone_wire (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  obtain rfl : pay = 4 := UInt64.toNat_inj.mp (hp.trans (by decide +kernel))
  exact ⟨t, p.run, (congrArg PortfolioHeader.capital hH).trans (by decide +kernel)⟩

end Percolator.Verify.PromiseCoreCranksFwd

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCranksFwd."
