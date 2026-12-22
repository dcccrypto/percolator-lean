/-
  Percolator.Verify.PromiseCoreWaveHandlersLiqFee — runtime-metadata layer and fee commit lift for
  opcode 12 (`Liquidate`). Proves `RtPres.*`, `rt_pres` tactic, kernel `*_rt` certificates, slot/data frame
  kit (`slots_of_data`, `clean_of_slots`, `liq_frame`, `others`, `clean_region`, `pp_of_agree`), `FeePost`,
  `xfer_frame`, `fee_core`, and `liq_fee_commit` (SPL Token v1 and Token-2022).
-/
import Percolator.Verify.PromiseCoreWaveHandlersTradeCore
import Percolator.Verify.PromiseCoreWaveHandlersVault

namespace Percolator.Verify.PromiseCoreWaveHandlersLiqFee

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.SplTransferAuto
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlers
open Percolator.Verify.PromiseCoreWaveHandlersTrade Percolator.Verify.PromiseCoreWaveHandlersTradeCore
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractSimpleSpecs (accountEq acctFit)

/-- Apply an `RtPres` certificate to one run. -/
theorem RtPres.run {α : Type} {m : SolanaM α} (hp : RtPres m) {s t : SvmState} {r : α} (h : m s = .ok r t) :
    RtMeta s t := hp s r t h
/-- A conditional keeps the runtime fields when both branches do. -/
theorem RtPres.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α} (ht : RtPres t) (he : RtPres e) :
    RtPres (if c then t else e) := by
  split
  · exact ht
  · exact he
/-- A dependent conditional keeps the runtime fields when both branches do. -/
theorem RtPres.dite {α : Type} (c : Prop) [Decidable c] {t : c → SolanaM α} {e : ¬ c → SolanaM α}
    (ht : ∀ h, RtPres (t h)) (he : ∀ h, RtPres (e h)) : RtPres (if h : c then t h else e h) := by
  split
  · exact ht _
  · exact he _
/-- A one-byte store writes memory only. -/
theorem RtPres.store8 (p o : UInt64) (v : UInt8) : RtPres (storeU8 p o v) :=
  fun _ _ _ h => (SvmStep.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩
/-- An eight-byte store writes memory only. -/
theorem RtPres.store64 (p o v : UInt64) : RtPres (storeU64 p o v) :=
  fun _ _ _ h => (SvmStep.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩
/-- `stackAlloc` moves the stack pointer only. -/
theorem RtPres.alloc (n : UInt64) : RtPres (stackAlloc n) :=
  fun _ _ _ h => (SvmStep.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩
/-- Checked in-place subtraction writes memory only. -/
theorem RtPres.sub (p o v e : UInt64) : RtPres (subU64At p o v e) := fun s r t h => by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Checked in-place addition writes memory only. -/
theorem RtPres.add (p o v : UInt64) : RtPres (addU64At p o v) := fun s r t h => by
  obtain ⟨-, -, -, rfl⟩ := (addU64At_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- The clock syscall writes five words of memory at most. -/
theorem RtPres.clock (p : UInt64) : RtPres (sysGetClock p) := fun s r t h => by
  unfold sysGetClock at h
  split at h
  · exact (SvmStep.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩
  · split at h
    · exact nomatch h
    · exact (SvmStep.ok.inj h).2 ▸ ⟨rfl, rfl, rfl, rfl⟩

open Lean Elab Tactic Meta in
/-- Reduce a head beta-redex, `have` or match in the program of an `RtPres` goal, or else unfold its head
    definition once. -/
elab "rt_delta" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  let core ← whnfCore t.appArg!
  if core != t.appArg! then
    return ← g.change (mkApp t.appFn! core)
  let some m ← unfoldDefinition? t.appArg! | throwError "rt_delta: no head definition"
  g.change (mkApp t.appFn! m)
/-- Prove `RtPres m` by walking `m`: pure steps, `bind`, both conditionals, the primitive certificates and the
    extra `rules` are matched syntactically, and any other head definition is unfolded once. -/
macro "rt_pres" " [" rules:term,* "]" : tactic => `(tactic| repeat' first
  | exact RtPres.of_pureM SvmPeel.PureOp.pureM
  | with_reducible refine RtPres.bind ?_ (fun _ => ?_)
  | with_reducible refine RtPres.ite _ ?_ ?_
  | with_reducible refine RtPres.dite _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible first
    | exact RtPres.md _ _ _
    | exact RtPres.store64 _ _ _
    | exact RtPres.store8 _ _ _
    | exact RtPres.alloc _
    | exact RtPres.sub _ _ _ _
    | exact RtPres.add _ _ _
    | exact RtPres.clock _
    $[| exact $rules]*
  | rt_delta)

/-- The all-legs freshness loop keeps the runtime fields from every index, for both `requireLocked` values. -/
theorem freshLoop_pres (pf fc cur idx : UInt64) (rl : Bool) : RtPres (checkAllLegsFreshLoop pf fc cur idx rl) := by
  rw [checkAllLegsFreshLoop]
  rt_pres [freshLoop_pres pf fc cur (idx + 1) rl]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have := UInt64.not_le.mp ‹¬ idx ≥ MAX_LEGS›
    have := LoopAuto.idx_succ_toNat this
    have := UInt64.lt_iff_toNat_lt.mp ‹idx < MAX_LEGS›
    omega

private theorem sync_pres (m p i c : UInt64) : RtPres (syncLegMargins m p i c) := by rt_pres []
private theorem winner_pres (d m f a : UInt64) : RtPres (realizeWinnerPnl d m f a) := by rt_pres []
private theorem firewall_pres (d m p lp a b : UInt64) (ab : Bool) : RtPres (settleFirewallLoss d m p lp a b ab) := by
  rt_pres []

section Kernels
variable {s t : SvmState} {r : UInt64}
theorem getClockSlot_rt (h : Percolator.Core.Kernels.getClockSlot s = .ok r t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem settleAndRefreshLeg_rt {d m p i cur : UInt64} {ab : Bool}
    (h : settleAndRefreshLeg d m p i cur ab s = .ok r t) : RtMeta s t :=
  RtPres.run (by rt_pres [sync_pres _ _ _ _, winner_pres _ _ _ _, firewall_pres _ _ _ _ _ _ _]) h
theorem checkAllLegsFreshLoop_rt {pf fc cur idx : UInt64} {rl : Bool}
    (h : checkAllLegsFreshLoop pf fc cur idx rl s = .ok () t) : RtMeta s t := freshLoop_pres pf fc cur idx rl s () t h
theorem effQtyCeil_rt {rb oi rw : UInt64} (h : effQtyCeil rb oi rw s = .ok r t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem legCloseCap_rt {rb oi rw : UInt64} (h : legCloseCap rb oi rw s = .ok r t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem computeMarginWithAdlFloor_rt {e oi rw mk bps fl : UInt64}
    (h : computeMarginWithAdlFloor e oi rw mk bps fl s = .ok r t) : RtMeta s t := RtPres.run (by rt_pres []) h
theorem mulDiv64_rt {a b d : UInt64} (h : Math.mulDiv64 a b d s = .ok r t) : RtMeta s t := RtPres.md a b d s r t h
theorem mulDiv64Ceil_rt {a b d : UInt64} (h : Math.mulDiv64Ceil a b d s = .ok r t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem set_capital_rt {p v : UInt64} (h : PortfolioHeader.set_capital p v s = .ok () t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem set_lockedMm_rt {p v : UInt64} (h : Leg.set_lockedMm p v s = .ok () t) : RtMeta s t :=
  RtPres.run (by rt_pres []) h
theorem sub_totalLockedMm_rt {p v e : UInt64} (h : PortfolioHeader.sub_totalLockedMm p v e s = .ok r t) : RtMeta s t :=
  RtPres.sub _ _ v e s r t h
theorem sub_totalCapital_rt {p v e : UInt64} (h : Dex.sub_totalCapital p v e s = .ok r t) : RtMeta s t :=
  RtPres.sub _ _ v e s r t h
theorem sub_vaultBalance_rt {p v e : UInt64} (h : Dex.sub_vaultBalance p v e s = .ok r t) : RtMeta s t :=
  RtPres.sub _ _ v e s r t h
end Kernels


section Frame
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey} {n : Nat}
  {b : TxSlotBundle c metas signers ix pid n}

/-- A frame on the data of some slots is a frame on those whole slots for account memory. -/
theorem slots_of_data {s t : SvmState} {l : List Nat} (frame : MemStackOr s t (b.inDirtyDataSlots l)) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots l x → t.mem x = s.mem x := fun x hx hn =>
  frame x fun h => h.elim (Nat.not_lt.mpr (Nat.le_trans (by decide) hx)) fun h =>
    hn (b.inDirtyDataSlots_sub_inDirtySlots h)

/-- A frame on some whole slots keeps every span inside a canonical slot that is not one of them. -/
theorem clean_of_slots {s t : SvmState} {l : List Nat} {i : Fin n} {p sz : UInt64}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots l x → t.mem x = s.mem x)
    (within : FrameAuto.WithinSlot b i p sz) (nd : b.nonDup i = true) (clean : i.val ∉ l) :
    AccMemUnchanged s t p sz := fun x hx =>
  (hFr x (Nat.le_trans (b.slot_info nd).1 (Nat.le_trans within.1 hx.1)) (by
    rintro ⟨j, hj, ndj, hf⟩
    have hne : i ≠ j := fun e => clean (e ▸ hj)
    obtain ⟨w1, w2⟩ := within
    obtain ⟨x1, x2⟩ := hx
    unfold FrameAuto.slotSize at w2
    unfold inSlotFull inSpanNat at hf
    rcases TxCommitFrame.slotDisjoint hne nd ndj with hsep | hsep
    all_goals omega)).symm

/-- The frame of a fee transfer in the middle of a handler: outside the slots of dex, market, portfolio, a second
    portfolio slot `q`, vault token account and recipient token account, account memory is unchanged. -/
theorem liq_frame {q : Nat} {sF sC sPost : SvmState} (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (xfer : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x)
    (tail : MemStackOr sC sPost (b.inDirtyDataSlots [0, 1, 2, q])) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, 2, q, 5, 3] x → sPost.mem x = b.sPre.mem x := by
  intro x hx hn
  have core (h : b.inDirtySlots [0, 1, 2, q] x) : False :=
    let ⟨i, hi, hd, hm⟩ := h
    hn ⟨i, List.mem_append_left [5, 3] hi, hd, hm⟩
  exact ((slots_of_data tail x hx core).trans (xfer x hx fun ⟨i, hi, hd, hm⟩ =>
    hn ⟨i, List.mem_append_right [0, 1, 2, q] hi, hd, hm⟩)).trans (slots_of_data pre x hx fun ⟨i, hi, hd, hm⟩ =>
      core ⟨i, List.mem_append_left [q] hi, hd, hm⟩)

/-- Every key outside the slots listed in `l` commits to its old account, and an absent one to at most an
    ownerless empty account. -/
theorem others (live : ExitViewAuto.ExistingFunded c metas) {l : List Nat} (hl : ∀ j ∈ l, j < n) {post : SvmState}
    (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots l x → post.mem x = b.sPre.mem x)
    {k : Pubkey} (hk : ∀ i : Fin n, i.val ∈ l → k ≠ b.key i) :
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  let D : Pubkey → Prop := fun p => ∃ i : Fin n, i.val ∈ l ∧ p = b.key i
  have memDirty (j : Nat) (hj : j < metas.length) (hm : j ∈ l) : D (metas[j]'hj).key := ⟨⟨j, hl j hm⟩, hm, rfl⟩
  have notDirty : ¬ D k := fun ⟨i, hi, e⟩ => hk i hi e
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := l)
    fun i hi => memDirty i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) hi
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    exact commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post l b.hB
      (fun x hlo h => frame x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun j hj _ hk' hm => notDirty (hk' ▸ memDirty j hj hm)) (fun missing => by cases ha.symm.trans missing)
      (live k)
  · exact commitTx_preserves_universal_acct_pred
      (fun p a => c.accts p = none → ¬ D p → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frame (fun _ j hj hk' nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk' ▸ hc) x (hk' ▸ hx) hw).elim)
      k a ha absent notDirty

/-- A frame on the data of other slots keeps a clean slot's owner field, length field and data bytes. -/
theorem clean_region {i : Fin n} (nd : b.nonDup i = true) {s t : SvmState} {dirty : List Nat}
    (frame : MemStackOr s t (b.inDirtyDataSlots dirty)) (clean : i.val ∉ dirty) (x : Ptr)
    (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) : t.mem x = s.mem x := by
  have hi := b.slot_info nd
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have h32v : (32 : UInt64).toNat = 32 := rfl
  have hsz : (UInt64.ofNat (88 + (b.acct i).data.size)).toNat = 88 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  refine ((b.slot_unchanged_of_memStackOr (frame.weaken fun _ h => b.inDirtyDataSlots_sub_inDirtySlots h)
    nd clean).1 x ?_).symm
  unfold inSpan inSpanNat at *
  omega

/-- A canonical portfolio slot whose record bytes agree between two states satisfies the portfolio clause. -/
theorem pp_of_agree {i : Fin n} (nd : b.nonDup i = true) (fit : PflOff.size.toNat ≤ (b.acct i).data.size)
    {s t : SvmState} (agree : AccMemUnchanged s t (b.dataPtr i.val) PflOff.size) : PP s t (b.dataPtr i.val) := by
  have vp := FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd
  exact (PP.of_eq ⟨PortfolioHeader.read_eq_of_mem_agree (Specs.legLayout.hdrSpan_valid vp) fun x hx =>
      agree x ⟨hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (by decide) _)⟩, fun j hj =>
    Leg.read_eq_of_mem_agree (legLayout_ptr (b.dataPtr i.val) j ▸ Specs.legLayout.elemSpan_valid vp hj) fun x hx =>
      agree x (Specs.legLayout.elemSpan_sub_totalSpan vp hj ((legLayout_ptr _ _).symm ▸ hx))⟩).1
end Frame

/-- The portfolio clause composes. -/
theorem pp_trans {s u t : SvmState} {p : Ptr} (a : PP s u p) (b : PP u t p) : PP s t p :=
  ⟨b.id.trans a.id, b.locks ∘ a.locks⟩

/-- What a run that pays `fee` out of the vault establishes about the dex and the market: the clause `DM` with
    the ledger `vaultBalance` lowered by exactly `fee` (and `fee` covered by it). -/
structure FeePost (ok : DexOp → Prop) (bad buf : Bool) (fee : UInt64) (D D' : Dex) (M M' : Market) : Prop where
  dex : (D'.magic, D'.quoteMint, D'.vaultPda) = (D.magic, D.quoteMint, D.vaultPda)
  funded : fee.toNat ≤ D.vaultBalance.toNat
  debit : D'.vaultBalance = D.vaultBalance - fee
  buckets : DexBucketsConserved D → DexBucketsConserved D'
  mktInv : MktGlobalInv M → MktGlobalInv M'
  mkt : (M'.magic, M'.dex, mktFrozenFields M', keptOf true bad buf M') =
    (M.magic, M.dex, mktFrozenFields M, keptOf true bad buf M)
  ins : InsRel M M'
  bufRel : M.status ≠ STATUS_RESOLVED → BufRel M M'
  dexStep : DexTrace ok D D'
variable {ok : DexOp → Prop} {bad buf : Bool}

/-- A fee step followed by a `DM` step is a fee step. -/
theorem FeePost.andThen {fee : UInt64} {D D1 D2 : Dex} {M M1 M2 : Market} (a : FeePost ok bad buf fee D D1 M M1)
    (b : DM ok bad buf D1 D2 M1 M2) : FeePost ok bad buf fee D D2 M M2 :=
  ⟨(congrArg (fun t => (t.1, t.2.1, t.2.2.1)) b.dex).trans a.dex, a.funded,
    (congrArg (fun t => t.2.2.2) b.dex).trans a.debit, b.buckets ∘ a.buckets, b.mktInv ∘ a.mktInv,
    b.mkt.trans a.mkt, a.ins.trans b.ins,
    fun h => (a.bufRel h).transLive (b.bufRel (mt a.ins.st.mp h)) (mt b.ins.st.mp (mt a.ins.st.mp h)),
    a.dexStep.trans b.dexStep⟩

section Typed
variable {w : TypedWorld} {o : LiveOp} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {n : Nat} {b : TxSlotBundle c metas signers ix w.progId n}

/-- A key whose account has a different data length than slot `i` is not the key of slot `i`. -/
theorem ne_of_size {i : Fin n} {k : Pubkey} {a : ChainAcct} {sz : Nat} (ha : c.accts k = some a)
    (hi : (b.acct i).data.size = sz) (hn : a.data.size ≠ sz) : k ≠ b.key i :=
  fun e => hn ((congrArg (·.data.size) (accountEq b (e ▸ ha))).symm.trans hi)

/-- The seven-slot prefix of a bundle whose first seven slots are canonical (the shape of the token-transfer
    lemmas). Slot pointers, keys, accounts and the serialized pre-state are those of the full bundle. -/
abbrev view7 (b : TxSlotBundle c metas signers ix w.progId n) (h7 : 7 ≤ n)
    (nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true) : Slots c metas signers ix w.progId :=
  mkStrictBundle b.hB (Nat.le_trans h7 b.hLen) fun i => b.hNonDup ⟨i.val, Nat.lt_of_lt_of_le i.isLt h7⟩ (nd _ i.isLt)
/-- Dirty data of slots below 7 is dirty data of the seven-slot prefix. -/
theorem view7_data {h7 : 7 ≤ n} {nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true} {l : List Nat}
    (hl : ∀ j ∈ l, j < 7) {x : UInt64} (h : b.inDirtyDataSlots l x) : (view7 b h7 nd).inDirtyDataSlots l x :=
  let ⟨i, hi, _, hm⟩ := h
  ⟨⟨i.val, hl _ hi⟩, hi, rfl, hm⟩
/-- A dirty slot of the seven-slot prefix is a dirty slot of the full bundle. -/
theorem view7_slots {h7 : 7 ≤ n} {nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true} {l : List Nat} {x : UInt64}
    (h : (view7 b h7 nd).inDirtySlots l x) : b.inDirtySlots l x :=
  let ⟨i, hi, _, hm⟩ := h
  ⟨Fin.castLE h7 i, hi, nd _ i.isLt, hm⟩

/-- **Frame of the liquidation fee transfer**, SPL Token v1 and Token-2022: after data writes on slots 0, 1, 2, the
    signed `transferChecked` from slot 5 to slot 3 writes no account memory outside those two slots and lowers the
    stack pointer by 448. -/
theorem xfer_frame {hCpi : VerifyCpiHandler} {sF sC : SvmState} {fee : UInt64} {dec bump : UInt8}
    (b : TxSlotBundle c metas signers ix w.progId n) (h7 : 7 ≤ n) (nd : ∀ i : Fin n, i.val < 7 → b.nonDup i = true)
    (tokProg : b.key (Fin.castLE h7 6) = splTokenProgId ∨ b.key (Fin.castLE h7 6) = splToken2022ProgId)
    (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (signer : VaultSigner hCpi w.progId b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF)
    (xfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      fee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC) :
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x) ∧
      sC.stackSp = sF.stackSp - 448 := by
  let b7 := view7 b h7 nd
  have n7 : ∀ i, b7.nonDup i = true := fun _ => rfl
  have pre7 : MemStackOr b7.sPre sF (b7.inDirtyDataSlots [0, 1, 2]) := pre.weaken fun _ h => view7_data (by decide) h
  have up (h : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b7.inDirtySlots [5, 3] x → sC.mem x = sF.mem x) :
      ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x :=
    fun x lo hn => h x lo fun h' => hn (view7_slots h')
  have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧ (b.slotPtr 0).toNat + 88 + _ + _ < 2 ^ 64 :=
    ⟨(b7.slot_info (n7 0)).1, (b7.slot_info (n7 0)).2.1⟩
  have key := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  obtain ⟨pol, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := id signer
  rcases tokProg with t1 | t22
  · have ctx := AgaveAuto.TransferContext.of_bundle (b := b7) (dirty := [0, 1, 2])
      ⟨6, 5, 4, 3, 5, n7 6, n7 5, n7 4, n7 3, n7 5, by decide, t1⟩ pre7
    obtain ⟨eff, -⟩ := transfer_effect_signed b7 n7 (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (dirty := [0, 1, 2]) (by decide) t1 pre7 (by decide) (by decide) signer xfer
    exact ⟨up (eff_frame_slots n7 eff), (spl_transfer_checked_signed_postgen_spec (by
      rw [hCpiS, hCalS, bytesToPubkey_pubkeyToBytes]
      exact pol) ⟨hSpLo, hSpHi⟩ (TransferGeometry.of_context ctx).1
      (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b7.keyPtr_spanValid (n7 0)).2 (fun _ => ctx.disjoint)
      xfer).2.2.2.1⟩
  · obtain ⟨sp, -, -, fr, -⟩ := tokenTransferCheckedSigned_tok22_frame b7 n7 (src := 5) (dst := 3) (mint := 4)
      (auth := 5) (dirty := [0, 1, 2]) pol w.hProgNe2022 pre7 hCpiS hCalS hPrivS hLensS hSpLo hSpHi (by omega)
      (by omega) ((b7.slot_hdr_info_of_unchanged (n7 6) (b7.hdr_unchanged_of_inDirtyDataSlots pre7 (n7 6))).1.trans
        t22) xfer
    exact ⟨up fr, sp⟩

/-- The committed facts that do not depend on the token program: the frame outside slots 0, 1, 2, `q`, 5, 3, the
    `DirtyOK` certificates of dex, market and both portfolios, and the committed dex with its debited ledger. -/
structure CoreOut (ok : DexOp → Prop) (w : TypedWorld) (bad buf : Bool)
    (b : TxSlotBundle c metas signers ix w.progId n) (h7 : 7 ≤ n) (q : Fin n) (fee : UInt64)
    (d : ChainAcct) (post : SvmState) : Prop where
  others : ∀ k, (∀ i : Fin n, i.val ∈ [0, 1, 2, q.val, 5, 3] → k ≠ b.key i) →
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0)
  dirty : ∀ i : Fin n, i.val ≤ 2 ∨ i = q →
    DirtyOK w (keptOf true bad buf) false c (commitTx c metas signers post) (b.key i)
  ins : ∀ a a', c.accts (b.key (Fin.castLE h7 1)) = some a →
    (commitTx c metas signers post).accts (b.key (Fin.castLE h7 1)) = some a' → InsRel (mktOf a) (mktOf a')
  buf : ∀ a a', c.accts (b.key (Fin.castLE h7 1)) = some a →
    (commitTx c metas signers post).accts (b.key (Fin.castLE h7 1)) = some a' → BufRel (mktOf a) (mktOf a')
  dex : ∃ d', (commitTx c metas signers post).accts (b.key (Fin.castLE h7 0)) = some d' ∧ IsDexAcct w.progId d' ∧
    (dexOf d').vaultPda = (dexOf d).vaultPda ∧ (dexOf d').quoteMint = (dexOf d).quoteMint ∧
    (DexBucketsConserved (dexOf d) → DexBucketsConserved (dexOf d')) ∧
    fee.toNat ≤ (dexOf d).vaultBalance.toNat ∧ (dexOf d').vaultBalance = (dexOf d).vaultBalance - fee ∧
    DexTrace ok (dexOf d) (dexOf d')

/-- **Commit of the typed accounts** around a mid-handler transfer whose memory writes stay inside slots 5 and 3:
    `CoreOut` from the two data frames, the CPI frame, the typed clauses before the CPI and the typed clauses
    after it. A second portfolio slot `q` with `7 ≤ q.val` is not written before the end of the CPI. -/
theorem fee_core (live : ExitViewAuto.ExistingFunded c metas)
    (hInv : w.Inv c) (h7 : 7 ≤ n) {q : Fin n} (hq : q.val = 2 ∨ 7 ≤ q.val)
    (nd : ∀ i : Fin n, i.val < 7 ∨ i = q → b.nonDup i = true) {sF sC sPost : SvmState} {fee : UInt64}
    {d m p l : ChainAcct}
    (hd : c.accts (b.key (Fin.castLE h7 0)) = some d) (hm : c.accts (b.key (Fin.castLE h7 1)) = some m)
    (hp : c.accts (b.key (Fin.castLE h7 2)) = some p) (hl : c.accts (b.key q) = some l)
    (isD : IsDexAcct w.progId d) (isM : IsMktAcct w.progId m) (isP : IsPflAcct w.progId p)
    (isL : IsPflAcct w.progId l)
    (wr : ∀ i : Fin n, i.val ≤ 2 ∨ i = q → metaIsWritable metas (b.key i) = true)
    (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (xfer : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [5, 3] x → sC.mem x = sF.mem x)
    (tail : MemStackOr sC sPost (b.inDirtyDataSlots [0, 1, 2, q.val]))
    (post1 : FeePost ok bad buf fee (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sF (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sF (b.dataPtr 1)))
    (pp1 : PP b.sPre sF (b.dataPtr 2))
    (post2 : DM ok bad buf (Dex.read sC (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0)) (Market.read sC (b.dataPtr 1))
        (Market.read sPost (b.dataPtr 1)) ∧ PP sC sPost (b.dataPtr 2) ∧ PP sC sPost (b.dataPtr q.val))
    (hLive : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED) :
    CoreOut ok w bad buf b h7 q fee d sPost := by
  have ndc (i : Fin n) (hi : i.val ≤ 2 ∨ i = q) : b.nonDup i = true := nd i (hi.imp_left fun h => by omega)
  have noTok (i : Fin n) (hi : i.val ≤ 2 ∨ i = q) : i.val ∉ [5, 3] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hi with h | rfl
    all_goals omega
  have rb (i : Fin n) (hi : i.val ≤ 2 ∨ i = q) {a : ChainAcct}
      (ha : c.accts (b.key i) = some a) : TxCommitFrame.SlotReadback b sPost i :=
    (TxCommitFrame.readback_of_header ⟨ndc i hi, wr i hi⟩
      (accountEq b ha ▸ live _ (wr i hi) _ ha) fun x hx => (hdr_clean pre (ndc i hi) x hx).trans
      ((clean_of_slots xfer (SlotFrameAuto.slotPrefix (ndc i hi) (by decide)) (ndc i hi) (noTok i hi) x hx).trans
        (hdr_clean tail (ndc i hi) x hx))).1
  have unch (i : Fin n) (hi : i.val ≤ 2 ∨ i = q) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size) :
      AccMemUnchanged sF sC (b.dataPtr i.val) sz :=
    clean_of_slots xfer (FrameAuto.slot_data_span (ndc i hi) (Nat.le_add_right_of_le fit)) (ndc i hi) (noTok i hi)
  have i0 : (Fin.castLE h7 0).val ≤ 2 ∨ Fin.castLE h7 0 = q := .inl (Nat.zero_le 2)
  have i1 : (Fin.castLE h7 1).val ≤ 2 ∨ Fin.castLE h7 1 = q := .inl (Nat.le_succ 1)
  have i2 : (Fin.castLE h7 2).val ≤ 2 ∨ Fin.castLE h7 2 = q := .inl (Nat.le_refl 2)
  have fd := acctFit b hd isD.2.1
  have fm := acctFit b hm isM.2.1
  have fp := acctFit b hp isP.2.1
  have fl := acctFit b hl isL.2.1
  have dC := Dex.read_eq_of_mem_agree (FrameAuto.slot_spanValid (FrameAuto.slot_data_span (ndc _ i0)
    (Nat.le_add_right_of_le fd)) (ndc _ i0)) (unch _ i0 fd)
  have mC := Market.read_eq_of_mem_agree (FrameAuto.slot_spanValid (FrameAuto.slot_data_span (ndc _ i1)
    (Nat.le_add_right_of_le fm)) (ndc _ i1)) (unch _ i1 fm)
  obtain ⟨dm, p2, pq⟩ := post2
  have post := post1.andThen (dC ▸ mC ▸ dm)
  have ppP : PP b.sPre sPost (b.dataPtr 2) := pp_trans (pp_trans pp1 (pp_of_agree (ndc _ i2) fp (unch _ i2 fp))) p2
  have ppQ : PP b.sPre sPost (b.dataPtr q.val) := by
    rcases hq with h | h
    · exact pp_trans (pp_trans (h ▸ pp1) (pp_of_agree (ndc q (.inr rfl)) fl (unch q (.inr rfl) fl))) pq
    · have clean : q.val ∉ [0, 1, 2] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      exact pp_trans (pp_of_agree (ndc q (.inr rfl)) fl fun x hx => (clean_of_slots (slots_of_data pre)
        (FrameAuto.slot_data_span (ndc q (.inr rfl)) (Nat.le_add_right_of_le fl)) (ndc q (.inr rfl)) clean x hx).trans
          (unch q (.inr rfl) fl x hx)) pq
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) := accountEq b hd ▸ Dex.readBytes_eq_read_pre b (ndc _ i0) fd
  have rd : dexOf _ = Dex.read sPost (b.dataPtr 0) := (rb _ i0 hd).readStruct (svm_codec Dex) fd
  have od := (accountEq b hd ▸ (rb _ i0 hd).owner_eq : _ = d.owner)
  have sd := (accountEq b hd ▸ (rb _ i0 hd).data_size_eq : _ = d.data.size)
  rw [← dR, ← rd] at post
  obtain ⟨dMagic, dMint, dPda⟩ := Prod.mk.inj post.dex |>.imp_right Prod.mk.inj
  refine ⟨fun k hk => others live (fun j hj => ?_) (liq_frame pre xfer tail) hk, fun i hi => ?_,
    fun a a' ha ha' => mkt_rel (ndc _ i1) hm isM (rb _ i1 hm) post.ins ha ha',
    fun a a' ha ha' => mkt_rel (ndc _ i1) hm isM (rb _ i1 hm) (post.bufRel hLive) ha ha',
    _, (rb _ i0 hd).lookup, ⟨od.trans isD.1, sd.trans isD.2.1, dMagic.trans isD.2.2⟩,
    dPda, dMint, post.buckets, post.funded, post.debit, post.dexStep⟩
  · have := q.isLt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  rcases hi with h | rfl
  · rcases i with ⟨_ | _ | _ | i, lt⟩
    · exact DirtyOK.sized hd (rb _ i0 hd).lookup (isD.2.1 ▸ by decide) (sd ▸ isD.2.1 ▸ by decide)
        (sd ▸ isD.2.1 ▸ by decide) (absurd · (not_retired isD.2.2))
    · exact mkt_ok hInv (ndc _ i1) hm isM (rb _ i1 hm) post.mktInv post.mkt
    · exact pfl_ok hInv (ndc _ i2) hp isP (rb _ i2 hp) ppP
    · exact absurd h (by simp)
  · exact pfl_ok hInv (ndc _ (.inr rfl)) hl isL (rb _ (.inr rfl) hl) ppQ

/-- **Liquidation fee-transfer commit lift, SPL Token v1 and Token-2022.** Data writes on slots 0, 1, 2, a signed
    `transferChecked` of `fee` from the vault token account (slot 5) to slot 3, then more data writes on slots 0, 1,
    2 and the portfolio slot `q` (`q = 2` for the three-record close, `7 ≤ q` for the takeover) commit to
    `StepFacts`: invariant (including `splCloseAuthOpt = 0` on the vault), frozen fields, and the vault ledger
    inequality with the ledger `vaultBalance` lowered by exactly `fee`. -/
theorem liq_fee_commit {hCpi : VerifyCpiHandler} {sF sC sPost : SvmState} {fee : UInt64} {dec bump : UInt8}
    (funds : ExitViewAuto.TransferFunds c metas)
    (hInv : w.Inv c) (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (hScope : w.VaultSeedScope .liquidate metas)
    (b : TxSlotBundle c metas signers ix w.progId n) (h7 : 7 ≤ n) {q : Fin n} (hq : q.val = 2 ∨ 7 ≤ q.val)
    (nd : ∀ i : Fin n, i.val < 7 ∨ i = q → b.nonDup i = true) {d m p l : ChainAcct}
    (hd : c.accts (b.key (Fin.castLE h7 0)) = some d) (hm : c.accts (b.key (Fin.castLE h7 1)) = some m)
    (hp : c.accts (b.key (Fin.castLE h7 2)) = some p) (hl : c.accts (b.key q) = some l)
    (isD : IsDexAcct w.progId d) (isM : IsMktAcct w.progId m) (isP : IsPflAcct w.progId p)
    (isL : IsPflAcct w.progId l)
    (wr : ∀ i : Fin n, i.val ≤ 2 ∨ i = q → metaIsWritable metas (b.key i) = true)
    (tokProg : b.key (Fin.castLE h7 6) = splTokenProgId ∨ b.key (Fin.castLE h7 6) = splToken2022ProgId)
    (vault : b.key (Fin.castLE h7 5) = (Dex.read b.sPre (b.dataPtr 0)).vaultPda)
    (vaultOwner : (b.acct (Fin.castLE h7 5)).owner = b.key (Fin.castLE h7 6))
    (pre : MemStackOr b.sPre sF (b.inDirtyDataSlots [0, 1, 2]))
    (signer : VaultSigner hCpi w.progId b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens sF)
    (xfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (b.slotPtr 5)
      fee dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump sF = .ok () sC)
    (tail : MemStackOr sC sPost (b.inDirtyDataSlots [0, 1, 2, q.val]))
    (post1 : FeePost ok bad buf fee (Dex.read b.sPre (b.dataPtr 0)) (Dex.read sF (b.dataPtr 0))
      (Market.read b.sPre (b.dataPtr 1)) (Market.read sF (b.dataPtr 1)))
    (pp1 : PP b.sPre sF (b.dataPtr 2))
    (post2 : DM ok bad buf (Dex.read sC (b.dataPtr 0)) (Dex.read sPost (b.dataPtr 0)) (Market.read sC (b.dataPtr 1))
        (Market.read sPost (b.dataPtr 1)) ∧ PP sC sPost (b.dataPtr 2) ∧ PP sC sPost (b.dataPtr q.val))
    (hLive : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED) :
    StepBoth (DexBucketsRel ok) InsRel w (keptOf true bad buf) .liquidate c (commitTx c metas signers sPost) := by
  have nd7 (i : Fin n) (hi : i.val < 7) : b.nonDup i = true := nd i (.inl hi)
  let b7 := view7 b h7 nd7
  have n7 : ∀ i, b7.nonDup i = true := fun _ => rfl
  have pre7 : MemStackOr b7.sPre sF (b7.inDirtyDataSlots [0, 1, 2]) := pre.weaken fun _ h => view7_data (by decide) h
  have hFr := (xfer_frame b h7 nd7 tokProg pre signer xfer).1
  have core := fee_core funds.existing hInv h7 hq nd hd hm hp hl isD isM isP isL wr pre hFr tail post1 pp1 post2 hLive
  have dR : dexOf d = Dex.read b.sPre (b.dataPtr 0) :=
    accountEq b hd ▸ Dex.readBytes_eq_read_pre b (nd7 _ (0 : Fin 7).isLt) (acctFit b hd isD.2.1)
  have hdrF (i : Fin 7) := b7.slot_hdr_info_of_unchanged (n7 i) (b7.hdr_unchanged_of_inDirtyDataSlots pre7 (n7 i))
  have sz0 : (b7.acct 0).data.size = Dex.size.toNat := (congrArg (·.data.size) (accountEq b hd)).trans isD.2.1
  have sz1 : (b7.acct 1).data.size = Market.size.toNat := (congrArg (·.data.size) (accountEq b hm)).trans isM.2.1
  have sz2 : (b7.acct 2).data.size = portfolioLayout.totalSize.toNat :=
    (congrArg (·.data.size) (accountEq b hp)).trans isP.2.1
  have szq : (b.acct q).data.size = portfolioLayout.totalSize.toNat :=
    (congrArg (·.data.size) (accountEq b hl)).trans isL.2.1
  have tokClean (i : Fin 7) (hi : i = 5 ∨ i = 3) : i.val ∉ [0, 1, 2, q.val] := by
    have : i.val = 5 ∨ i.val = 3 := hi.imp (congrArg Fin.val) (congrArg Fin.val)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have viaCore (tok : ∀ i : Fin 7, i = 5 ∨ i = 3 →
      DirtyOK w (keptOf true bad buf) false c (commitTx c metas signers sPost) (b7.key i)) :=
    stepFacts_core (o := .liquidate) hInv (fun k => ∃ i : Fin n, i.val ∈ [0, 1, 2, q.val, 5, 3] ∧ k = b.key i)
      (fun k a nk ha => ⟨a, (core.others k fun i hi e => nk ⟨i, hi, e⟩).1 a ha, rfl, rfl⟩)
      (fun k nk hn => (core.others k fun i hi e => nk ⟨i, hi, e⟩).2 hn) (by
        rintro k ⟨i, hi, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with e | e | e | e | e | e
        · exact core.dirty i (.inl (by omega))
        · exact core.dirty i (.inl (by omega))
        · exact core.dirty i (.inl (by omega))
        · exact core.dirty i (.inr (Fin.ext e))
        · exact (Fin.ext e : i = Fin.castLE h7 5) ▸ tok 5 (.inl rfl)
        · exact (Fin.ext e : i = Fin.castLE h7 3) ▸ tok 3 (.inr rfl))
  have relOf {R : Market → Market → Prop} (hR : ∀ M, R M M)
      (hM1 : ∀ a a', c.accts (b7.key 1) = some a →
        (commitTx c metas signers sPost).accts (b7.key 1) = some a' → R (mktOf a) (mktOf a'))
      (tok : ∀ i : Fin 7, i = 5 ∨ i = 3 → ∀ a a', c.accts (b7.key i) = some a →
        (commitTx c metas signers sPost).accts (b7.key i) = some a' → IsMktAcct w.progId a → R (mktOf a) (mktOf a')) :
      MktsRel R w.progId c (commitTx c metas signers sPost) := by
    intro k a a' ha ha' isA _
    by_cases hk : ∃ i : Fin n, i.val ∈ [0, 1, 2, q.val, 5, 3] ∧ k = b.key i
    · obtain ⟨i, hi, rfl⟩ := hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with e | e | e | e | e | e
      · obtain rfl : i = Fin.castLE h7 0 := Fin.ext e
        exact (not_sized hd ha isD.2.1 isA (by decide)).elim
      · obtain rfl : i = Fin.castLE h7 1 := Fin.ext e
        exact hM1 a a' ha ha'
      · obtain rfl : i = Fin.castLE h7 2 := Fin.ext e
        exact (not_sized hp ha isP.2.1 isA (by decide)).elim
      · obtain rfl : i = q := Fin.ext e
        exact (not_sized hl ha isL.2.1 isA (by decide)).elim
      · obtain rfl : i = Fin.castLE h7 5 := Fin.ext e
        exact tok 5 (.inl rfl) a a' ha ha' isA
      · obtain rfl : i = Fin.castLE h7 3 := Fin.ext e
        exact tok 3 (.inr rfl) a a' ha ha' isA
    · cases Option.some.inj (((core.others k fun i hi e => hk ⟨i, hi, e⟩).1 a ha).symm.trans ha')
      exact hR _
  have notSlot {k : Pubkey} {a : ChainAcct} (ha : c.accts k = some a) (h0 : k ≠ b7.key 0)
      (h1 : a.data.size ≠ Market.size.toNat) (h2 : a.data.size ≠ portfolioLayout.totalSize.toNat)
      (h5 : k ≠ b7.key 5) (h3 : k ≠ b7.key 3) (i : Fin n) (hi : i.val ∈ [0, 1, 2, q.val, 5, 3]) : k ≠ b.key i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h | h | h | h
    · exact (Fin.ext h : i = Fin.castLE h7 0) ▸ h0
    · exact (Fin.ext h : i = Fin.castLE h7 1) ▸ ne_of_size (b := b7) (i := 1) ha sz1 h1
    · exact (Fin.ext h : i = Fin.castLE h7 2) ▸ ne_of_size (b := b7) (i := 2) ha sz2 h2
    · exact (Fin.ext h : i = q) ▸ ne_of_size ha szq h2
    · exact (Fin.ext h : i = Fin.castLE h7 5) ▸ h5
    · exact (Fin.ext h : i = Fin.castLE h7 3) ▸ h3
  rcases tokProg with t1 | t22
  · obtain ⟨eff, pda⟩ := transfer_effect_signed b7 n7 (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (dirty := [0, 1, 2]) (by decide) t1 pre7 (by decide) (by decide) signer xfer
    have same (i : Fin 7) (hi : i = 5 ∨ i = 3) : AccMemUnchanged sPost sC (b7.slotPtr i.val) 253 :=
      fun x hx => (clean_of_slots (slots_of_data tail) (SlotFrameAuto.slotPrefix (i := Fin.castLE h7 i)
        (nd7 _ i.isLt) (by decide)) (nd7 _ i.isLt) (tokClean i hi) x hx).symm
    obtain ⟨srcLive, dstLive⟩ := eff.funding funds
    obtain ⟨s', hsc, hso, hssz, hsm, hsw, hss, hsmg, hsd, hsa, hsx, -⟩ :=
      tok_commit b7 (n7 5) eff.srcSize eff.srcWritable srcLive
      eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm) (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
      (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead)) eff.spl.srcState (same 5 (.inl rfl))
    obtain ⟨d2, hdc, hdo, hdsz, hdm, hdw, hds, hdmg, hdd, hda, hdx, -⟩ :=
      tok_commit b7 (n7 3) eff.dstSize eff.dstWritable dstLive
      eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm) (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
      (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead)) eff.spl.dstState (same 3 (.inr rfl))
    obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
    rw [show splBalance sF (b7.slotPtr (5 : Fin 7).val) = _ from congrArg VaultTokenFields.amount eff.srcRead]
      at funded debit
    rw [show splBalance sF (b7.slotPtr (3 : Fin 7).val) = _ from congrArg VaultTokenFields.amount eff.dstRead]
      at noOverflow credit
    have kept i hi := closeAuth_kept b7 (i := i) (n7 5) (n7 3) (by decide) hi eff.spl.frame
    have notMkt {R : Market → Market → Prop} : ∀ i : Fin 7, i = 5 ∨ i = 3 → ∀ a a', c.accts (b7.key i) = some a →
        (commitTx c metas signers sPost).accts (b7.key i) = some a' → IsMktAcct w.progId a →
        R (mktOf a) (mktOf a') := by
      rintro i (rfl | rfl) a a' ha - isA
      · exact absurd (eff.srcSize.symm.trans ((congrArg (·.data.size) (accountEq b7 ha)).trans isA.2.1)) (by decide)
      · exact absurd (eff.dstSize.symm.trans ((congrArg (·.data.size) (accountEq b7 ha)).trans isA.2.1)) (by decide)
    have dexRel : DexsRel (DexBucketsRel ok) w.progId w.dexKey c (commitTx c metas signers sPost) := by
      intro dA dA' hD hD' isDex _
      by_cases tracked : b7.key 0 = w.dexKey
      · obtain ⟨d', hd', -, -, -, -, -, -, trD⟩ := core.dex
        cases Option.some.inj ((tracked ▸ hd).symm.trans hD)
        cases Option.some.inj ((tracked ▸ hd').symm.trans hD')
        exact .ofTrace trD
      · have dkeep := (core.others _ (notSlot hD (Ne.symm tracked) (isDex.2.1 ▸ by decide) (isDex.2.1 ▸ by decide)
          (ne_of_size hD eff.srcSize (isDex.2.1 ▸ by decide)) (ne_of_size hD eff.dstSize (isDex.2.1 ▸ by decide)))).1
          dA hD
        cases Option.some.inj (dkeep.symm.trans hD')
        exact .ofEq rfl
    refine ⟨viaCore (by
      rintro i (rfl | rfl)
      · exact PromiseCoreWaveHandlersVault.dirtyOK_token (token_slot_present eff.srcSize) hsc eff.srcSize hssz hso hsmg
      · exact PromiseCoreWaveHandlersVault.dirtyOK_token (token_slot_present eff.dstSize) hdc eff.dstSize hdsz hdo
          hdmg) ?_, relOf (fun _ => .refl) core.ins notMkt, relOf (fun _ => .refl) core.buf notMkt, dexRel,
        fun h => (h.2.2.1 rfl).elim⟩
    intro dA vA hD hV isDex vaultK conserved token mintKey owner delegate closeAuth backed
    obtain ⟨d', hd', isD', pdaE, mintE, buck, fundedD, debitD, -⟩ := core.dex
    by_cases tracked : b7.key 0 = w.dexKey
    · cases Option.some.inj ((tracked ▸ hd).symm.trans hD)
      have k5 : w.vaultKey = b7.key 5 := (vault.trans ((congrArg Dex.vaultPda dR).symm.trans vaultK)).symm
      obtain rfl : b7.acct 5 = vA := accountEq b7 (k5 ▸ hV)
      have bal : s'.splAmount = (b7.acct 5).splAmount - fee := hsa.trans debit
      have f' : fee.toNat ≤ (b7.acct 5).splAmount.toNat := funded
      refine ⟨d', s', tracked ▸ hd', isD', pdaE.trans vaultK, buck conserved, mintE, k5 ▸ hsc,
        ⟨hso.trans eff.srcOwner, hssz, hss⟩, hsm.trans (eff.srcMintPre.symm.trans (mintKey.trans mintE.symm)),
        hsw.trans owner, hsd.trans (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans
          delegate)), (hsx.trans ((kept _ (.inl rfl)).trans (congrArg (·.closeOpt) eff.srcRead))).trans closeAuth,
        ?_, ?_, fun h => absurd h (by decide)⟩
      all_goals
        rw [debitD, bal, MathAuto.toNat_sub_eq fundedD, MathAuto.toNat_sub_eq f']
        omega
    · have dkeep := (core.others _ (notSlot hD (Ne.symm tracked) (isDex.2.1 ▸ by decide) (isDex.2.1 ▸ by decide)
        (ne_of_size hD eff.srcSize (isDex.2.1 ▸ by decide)) (ne_of_size hD eff.dstSize (isDex.2.1 ▸ by decide)))).1
        dA hD
      have v5 : w.vaultKey ≠ b7.key 5 := fun e => by
        have h := pda (e ▸ w.vaultKey_not_mem_signers hSig)
        rw [show readPubkey sF (AccountView.keyPtr (b7.slotPtr 0)) = b7.key 0 from (hdrF 0).1, ← e] at h
        exact tracked (w.vaultPdaTargetSeedUnique _ bump
          (hScope rfl (Nat.lt_of_lt_of_le (by decide) b7.hLen) bump) h).1
      by_cases dest : w.vaultKey = b7.key 3
      · obtain rfl : b7.acct 3 = vA := accountEq b7 (dest ▸ hV)
        have bal : d2.splAmount = (b7.acct 3).splAmount + fee := hda.trans credit
        have room : (b7.acct 3).splAmount.toNat + fee.toNat < 2 ^ 64 := noOverflow
        refine ⟨dA, d2, dkeep, isDex, vaultK, conserved, rfl, dest ▸ hdc, ⟨hdo.trans eff.dstOwner, hdsz, hds⟩,
          hdm.trans (eff.dstMintPre.symm.trans mintKey), hdw.trans owner,
          (hdd.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead))).trans delegate,
          (hdx.trans ((kept _ (.inr rfl)).trans (congrArg (·.closeOpt) eff.dstRead))).trans closeAuth, ?_, ?_,
          fun h => absurd h (by decide)⟩
        all_goals
          rw [bal, UInt64.toNat_add, Nat.mod_eq_of_lt room]
          omega
      · exact ⟨dA, vA, dkeep, isDex, vaultK, conserved, rfl, (core.others _ (notSlot hV
          (ne_of_size hV sz0 (token.2.1 ▸ by decide)) (token.2.1 ▸ by decide) (token.2.1 ▸ by decide) v5 dest)).1 vA hV,
          token, mintKey, owner, delegate, closeAuth, backed, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  · obtain ⟨pol, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := signer
    have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat ∧ (b.slotPtr 0).toNat + 88 + _ + _ < 2 ^ 64 :=
      ⟨(b7.slot_info (n7 0)).1, (b7.slot_info (n7 0)).2.1⟩
    have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
    obtain ⟨_, _, _, _, hKeep, foreign, hGuard, _⟩ := tokenTransferCheckedSigned_tok22_frame b7 n7 (src := 5) (dst := 3)
      (mint := 4) (auth := 5) (dirty := [0, 1, 2]) pol w.hProgNe2022 pre7 hCpiS hCalS hPrivS hLensS hSpLo hSpHi
      (by omega) (by omega) ((hdrF 6).1.trans t22) xfer
    have keep (i : Fin 7) (hi : i = 5 ∨ i = 3) (hOwn : (b7.acct i).owner ≠ splToken2022ProgId) :=
      keep_of_mem (n7 i) (foreign.live funds.existing i hOwn tail (nd7 (Fin.castLE h7 i) i.isLt))
        fun x hx => (clean_region (nd7 (Fin.castLE h7 i) i.isLt) tail (tokClean i hi) x hx).trans
        ((hKeep i ((hdrF i).2.1 ▸ hOwn) x hx).trans
          (clean_region (n7 i) pre7 (hi.elim (· ▸ by decide) (· ▸ by decide)) x hx))
    have noEsc (i : Fin 7) (hi : i = 5 ∨ i = 3) (hOwn : (b7.acct i).owner = splToken2022ProgId) (a' : ChainAcct)
        (ha' : (commitTx c metas signers sPost).accts (b7.key i) = some a') : a'.owner ≠ w.progId := by
      rcases hw : metaIsWritable metas (b7.key i) with _ | _
      · rw [commitTx_readOnly_eq c metas signers sPost hw] at ha'
        exact fun e => w.hProgNe2022 (e.symm.trans (AgaveAuto.acctOrEmpty_eq_of_lookup ha' ▸ hOwn))
      · have hInfo := b.slot_info (nd7 (Fin.castLE h7 i) i.isLt)
        have ho := ownerPtr_toNat_of_lt (a := b.slotPtr (Fin.castLE h7 i).val) (by omega)
        rw [(commitTx_writable_at_slot_some c metas signers sPost hw
          (Nat.lt_of_lt_of_le i.isLt b7.hLen) rfl (b7.hNonDup i (n7 i)) ha').2, readChainAcctFromSlot_owner]
        exact fun e => w.hProgNe2022 (e.symm.trans ((readPubkey_eq_of_memEqRange (by omega)
          fun x hx => clean_region (nd7 (Fin.castLE h7 i) i.isLt) tail (tokClean i hi) x (Or.inl hx)).trans
            (hGuard h22 i hi ((hdrF i).2.1.trans hOwn))))
    have tokEq {R : Market → Market → Prop} (hR : ∀ M, R M M) : ∀ i : Fin 7, i = 5 ∨ i = 3 → ∀ a a',
        c.accts (b7.key i) = some a → (commitTx c metas signers sPost).accts (b7.key i) = some a' →
        IsMktAcct w.progId a → R (mktOf a) (mktOf a') := fun i hi a a' ha ha' isA => by
      by_cases hOwn : (b7.acct i).owner = splToken2022ProgId
      · exact absurd (isA.1.symm.trans ((congrArg (·.owner) (accountEq b7 ha)).symm.trans hOwn)) w.hProgNe2022
      · obtain ⟨a2, h2, -, data⟩ := (keep i hi hOwn).1 a ha
        cases Option.some.inj (h2.symm.trans ha')
        have heq : mktOf a' = mktOf a := by rw [mktOf, mktOf, data]
        exact heq ▸ hR _
    have own5 : (b7.acct 5).owner = splToken2022ProgId := vaultOwner.trans t22
    have keep22 {k : Pubkey} {a : ChainAcct} (hk : c.accts k = some a) (h0 : k ≠ b7.key 0)
        (h1 : a.data.size ≠ Market.size.toNat) (h2 : a.data.size ≠ portfolioLayout.totalSize.toNat)
        (hOwn : a.owner ≠ splToken2022ProgId) :
        ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data := by
      by_cases e5 : k = b7.key 5
      · exact absurd ((congrArg (·.owner) (accountEq b7 (e5 ▸ hk))).symm.trans own5) hOwn
      by_cases e3 : k = b7.key 3
      · subst e3
        exact (keep 3 (.inr rfl) (accountEq b7 hk ▸ hOwn)).1 a hk
      · exact ⟨a, (core.others k (notSlot hk h0 h1 h2 e5 e3)).1 a hk, rfl, rfl⟩
    have untrackedInv : w.dexKey ≠ b7.key 0 := fun e => by
      obtain ⟨dA, vA, hD, -, vaultK, -, hV, token, -⟩ := id hInv
      cases Option.some.inj ((e ▸ hD).symm.trans hd)
      have k5 : w.vaultKey = b7.key 5 := (vault.trans ((congrArg Dex.vaultPda dR).symm.trans vaultK)).symm
      exact absurd (((congrArg (·.owner) (accountEq b7 (k5 ▸ hV))).symm.trans own5).symm.trans token.1) (by decide)
    have dexRel : DexsRel (DexBucketsRel ok) w.progId w.dexKey c (commitTx c metas signers sPost) := by
      intro dA dA' hD hD' isDex _
      obtain ⟨d', hdc, -, bytes⟩ := keep22 hD untrackedInv (isDex.2.1 ▸ by decide) (isDex.2.1 ▸ by decide)
        (isDex.1 ▸ w.hProgNe2022)
      cases Option.some.inj (hdc.symm.trans hD')
      exact .ofEq (by simp only [DexBucketsEq, dexOf, bytes])
    refine ⟨viaCore (fun i hi => ?_) ?_, relOf (fun _ => .refl) core.ins (tokEq (fun _ => .refl)),
      relOf (fun _ => .refl) core.buf (tokEq (fun _ => .refl)), dexRel, fun h => (h.2.2.1 rfl).elim⟩
    · by_cases hOwn : (b7.acct i).owner = splToken2022ProgId
      · have ownA (a : ChainAcct) (ha : c.accts (b7.key i) = some a) : a.owner = splToken2022ProgId :=
          (congrArg (·.owner) (accountEq b7 ha)).symm.trans hOwn
        exact ⟨fun _ ha hm _ => absurd hm.1 (noEsc i hi hOwn _ ha), fun _ ha hp _ => absurd hp.1 (noEsc i hi hOwn _ ha),
          fun _ _ ha hm _ => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022,
          fun _ _ ha hr => absurd (hr.1.symm.trans (ownA _ ha)) w.hProgNe2022,
          fun _ _ ha hm => absurd (hm.1.symm.trans (ownA _ ha)) w.hProgNe2022⟩
      · exact DirtyOK.unchanged hInv (keep i hi hOwn).1 (keep i hi hOwn).2
    intro dA vA hD hV isDex vaultK conserved token mintKey owner delegate closeAuth backed
    obtain ⟨d', hdc, ho, bytes⟩ := keep22 hD untrackedInv (isDex.2.1 ▸ by decide) (isDex.2.1 ▸ by decide)
      (isDex.1 ▸ w.hProgNe2022)
    obtain ⟨v', hv', vo, vd⟩ := keep22 hV (ne_of_size hV sz0 (token.2.1 ▸ by decide)) (token.2.1 ▸ by decide)
      (token.2.1 ▸ by decide) (token.1 ▸ by decide)
    have read : dexOf d' = dexOf dA := congrArg Dex.readBytes bytes
    obtain ⟨init, hm', hw', del, balance, cls⟩ := spl_eq_of_data_eq vo vd
    exact ⟨d', v', hdc, by simpa only [IsDexAcct, dexOf, ho, bytes] using isDex, read ▸ vaultK, read ▸ conserved,
      congrArg Dex.quoteMint read, hv', init.mpr token, read ▸ hm'.trans mintKey, hw'.trans owner, del.trans delegate,
      cls.trans closeAuth, read ▸ balance ▸ backed, read ▸ balance ▸ Nat.le_refl _,
      fun _ => Nat.le_of_eq (congrArg UInt64.toNat balance.symm)⟩
end Typed

end Percolator.Verify.PromiseCoreWaveHandlersLiqFee
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersLiqFee."
