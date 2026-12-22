/-
  Percolator.Verify.PromiseCompanionFootprints
  Write footprints of compiled companion programs (#176): `OwnData`/`HandlerFoot` kit on top of
  `LeanSVM.Verify.TxCpiFrameAuto` (`ActFrame`, `Rec`, `off_rec`) and `LeanSVM.Verify.TxCpiWallAuto`, plus the two
  CPI-free matchers.
  PROVED here:
  * Kit. `rec_close` and `foot_go` over `TxCpiFrameAuto.ActFrame`, `OwnData s input accs ixLen` (data bytes of
    REAL non-duplicate serialized slots whose owner field equals the running program id in `s`), and
    `HandlerFoot room m`. `HandlerFoot.kept` / `.txPreserves` / `.exec` lift through `commitTx` and
    `executeChainTxnWithCpi`: every funded account owned by another program stays equal in the account database.
  * `LimitMatcher`, all six opcodes of the compiled dispatch (unknown opcodes never succeed):
    `limitMatcher_dispatch_foot` is `HandlerFoot 2048`, and `limitMatcher_foreign_kept` /
    `limitMatcher_exec_foreign_kept` lift it through `commitTx` and `executeChainTxnWithCpi`.
  * `OracleAmmMatcher`, all four opcodes (0 `InitOracleAmm`, 2 `OracleAmmQuote`, 3 `RequestAmmExit`,
    4 `CancelAmmExit`, any other opcode never succeeds): `oracleAmm_dispatch_foot`, and
    `oracleAmm_dispatch_foreign_kept` / `oracleAmm_exec_foreign_kept`. Both lifts assume `AgaveTxBounds` and
    `CpiPolicyAgave progId hCpi` (`TxPreserves` requires the policy, `HandlerFoot.kept` does not use it).
    Both footprints ASSUME 2,048 bytes of stack room (`2048 ≤ s.stackSp.toNat`, discharged in the lifts) and claim
    nothing about bytes below the entry stack pointer. Neither matcher performs a CPI.
  * Generic CPI write-wall theorems (`InWindow`, `cpi_wall`, `cpi_wall_direct`, `cpi_keeps_meta`) live in
    `LeanSVM.Verify.TxCpiWallAuto`.
  NOT proved here: a CPI write window in `OwnData` (a `HandlerFoot` can only hold for a program whose successful
  runs perform no state-changing CPI). Accounts absent before the transaction (`commitTx` materializes absent
  writable keys). ANY handler or dispatch statement of the seven CPI-bearing companions (`InsuranceModule`,
  `PercolatorVault`, `IncentivesModule`, `GovernanceModule`, `RewardModule`, `OracleAdapter`, `EwmaOracle`).
  `ForeignKept` is false for them: their CPIs change callee-owned accounts, and some init handlers write accounts
  that start system-owned.
-/
import LeanSVM.Verify.DispatchWaveAuto
import LeanSVM.Verify.TxCpiWallAuto
import Percolator.LimitMatcher
import Percolator.Verify.TypedOracleAmmSpecs
import LeanSVM.Verify.CpiLoopSpecs
namespace Percolator.Verify.PromiseCompanionFootprints

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.DispatchWaveAuto LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.TxCpiWallAuto

/-! ### Walls -/
/-- `x` is a data byte of a real non-duplicate slot `k` of the serialized input whose owner field in `s` equals the
    program id serialized after the instruction data. Slots are indexed, so a forged header cannot qualify. -/
def OwnData (s : SvmState) (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (x : Ptr) : Prop :=
  ∃ k, ∃ hk : k < accs.length, (accs[k]'hk).isDup = false ∧
    readPubkey s (AccountView.ownerPtr (accPtr input accs k)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
    (x - AccountView.dataPtr (accPtr input accs k)).toNat <
      (s.readU64 (accPtr input accs k + ABI.accDataLenOffset)).toNat
/-- Program-specific span rule for `rec_close`. A program leaf extends it with `macro_rules`. -/
syntax "rec_span" : tactic
macro_rules | `(tactic| rec_span) => `(tactic| fail "rec_span: no program span rule applies")
/-- Close `W x → Rec d n x` for a union `W` of written spans. -/
macro "rec_close" : tactic => `(tactic| (
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals first
    | rec_span
    | (with_reducible refine off_rec ?_
       first
         | decide
         | omega
         | (simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
            omega))
    | with_reducible exact id
    | exact False.elim))

/-! ### Structural footprints via `TxCpiFrameAuto.ActFrame` -/
theorem act_mulDiv {W : Ptr → Prop} {a b c : UInt64} : ActFrame W 8 (Math.mulDiv64 a b c) :=
  fun s r t hr e => by
    have cfg : CfgEq s t := (mulDiv64_state_eq a b c r s t e).elim
      (fun h => h ▸ CfgEq.refl _) (fun h => h ▸ CfgEq.refl _)
    svm_symexec e
    exact ⟨AccountFrameAuto.StepFrame.of_symexec (hframe.weaken fun _ => False.elim) hstack, cfg⟩

theorem act_mulDivCeil {W : Ptr → Prop} {a b c : UInt64} :
    ActFrame W 8 (Math.mulDiv64Ceil a b c) := by
  unfold Math.mulDiv64Ceil
  exact (ActFrame.bind (ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _) fun _ =>
    ActFrame.bind act_mulDiv fun _ => ActFrame.ite (fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _) fun _ => ActFrame.ite (fun _ => ActFrame.pureOp _)
      fun _ => ActFrame.pureOp _).start (by decide)

open Lean Meta Elab Tactic in
/-- Peel a leading `have`/`let` of the program in an `ActFrame W k _` goal: a join point (a function into
    `SolanaM`) is analysed ONCE and becomes an opaque local with its `ActFrame` hypothesis. Any other binding is
    inlined. The continuation proof sits behind `id`, so instantiation does not substitute the join point into it. -/
elab "foot_let" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``ActFrame 4 do throwError "foot_let: not an `ActFrame` goal"
  let .letE n ty v b _ := tgt.appArg!.consumeMData | throwError "foot_let: no leading binding"
  let withProg (e : Expr) : Expr := mkApp tgt.appFn! e
  if ty.isForall && ty.getForallBody.isAppOf ``SolanaM then
    let kj ← mkFreshExprMVar (mkConst ``Nat)
    let spec (jp : Expr) : MetaM Expr := forallTelescope ty fun xs _ => do
      mkForallFVars xs (← mkAppM ``ActFrame #[tgt.getArg! 0, kj, (mkAppN jp xs).headBeta])
    let hv ← mkFreshExprSyntheticOpaqueMVar (← spec v)
    let hbTy ← withLocalDeclD n ty fun jp => do
      withLocalDeclD `hjp (← spec jp) fun h => mkForallFVars #[jp, h] (withProg (b.instantiate1 jp))
    let hb ← mkFreshExprSyntheticOpaqueMVar hbTy
    g.assign (mkApp2 (← mkAppM ``id #[hb]) v hv)
    replaceMainGoal [hv.mvarId!, hb.mvarId!]
  else
    replaceMainGoal [← g.replaceTargetDefEq (withProg (b.instantiate1 v))]
open Lean Elab Tactic in
/-- Close a join-point call `ActFrame W k (jp xs)` by the `ActFrame` hypothesis recorded for `jp`. -/
elab "foot_call" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let jp := tgt.appArg!.getAppFn
  unless tgt.isAppOfArity ``ActFrame 4 && jp.isFVar do throwError "foot_call: not a join-point call"
  for d in ← getLCtx do
    let body := d.type.getForallBody
    if body.isAppOfArity ``ActFrame 4 && body.appArg!.getAppFn == jp then
      evalTactic (← `(tactic| with_reducible exact $(mkIdent d.userName) ..))
      return
  throwError "foot_call: no ActFrame hypothesis for this join point"
open Lean Elab Tactic in
/-- `apply` an `ActFrame` rule, leaving its stack budgets as metavariables for later unification. -/
elab "foot_rule " t:term : tactic => do
  evalTactic (← `(tactic| with_reducible apply $t))
  setGoals (← (← getGoals).filterM fun g => do return !(← g.getType).isConstOf ``Nat)
/-- Structural footprint analysis of an `ActFrame W ?k m` goal, with extra rules `rs` for helpers `m` calls. -/
syntax "foot_go" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| foot_go) => `(tactic| foot_go [])
  | `(tactic| foot_go [$rs,*]) => `(tactic| repeat' first
      | with_reducible intro _
      | foot_let
      | foot_call
      | foot_rule ActFrame.bind
      | (foot_rule ActFrame.ite
         all_goals (
           intro hc
           try simp only [Bool.and_eq_true, decide_eq_true_eq] at hc))
      | (foot_rule ActFrame.storeU8
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU16
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU32
         intro x
         rec_close)
      | (foot_rule ActFrame.storeU64
         intro x
         rec_close)
      | (foot_rule ActFrame.pubkeyCopy
         intro x
         rec_close)
      | (foot_rule ActFrame.zeroWords
         intro x
         rec_close)
      | with_reducible exact act_mulDiv
      | with_reducible exact act_mulDivCeil
      | with_reducible exact ActFrame.pureOp _
      $[| with_reducible exact $rs]*)

/-! ### Handler walls on a serialized input -/
variable {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64} {s t : SvmState}
/-- A frame inside the first `m` data bytes of slot `k`, whose owner is the program and whose data length is at
    least `m`, is an `OwnData` frame. -/
theorem own_frame {W : Ptr → Prop} {n : UInt64} {k m : Nat} (fr : SymFrame W s t) (hk : k < accs.length)
    (nd : (accs[k]'hk).isDup = false)
    (own : readPubkey s (AccountView.ownerPtr (accPtr input accs k)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (len : s.readU64 (accPtr input accs k + ABI.accDataLenOffset) = n) (le : m ≤ n.toNat)
    (sub : ∀ x, W x → Rec (AccountView.dataPtr (accPtr input accs k)) m x) :
    SymFrame (OwnData s input accs ixLen) s t :=
  fr.weaken fun x hx => ⟨k, hk, nd, own, by
    have := Rec.iff_sub.mp (sub x hx)
    rw [len]
    omega⟩
/-- Slot 0 of a strictly parsed input is a real non-duplicate slot and `pid` is the program-id pointer. -/
def Slot0 (input : Ptr) (accs : List SerializedAccSpec) (ixLen : UInt64) (a0 pid : Ptr) : Prop :=
  ∃ hk : 0 < accs.length, a0 = accPtr input accs 0 ∧ pid = afterAccsPtr input accs + 8 + ixLen ∧
    (accs[0]'hk).isDup = false
theorem slot2 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict2 input e s = .ok (a0, a1, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, ep, nd, _⟩ := hv.parseStrict2_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot3 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict3 input e s = .ok (a0, a1, a2, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, ep, nd, _⟩ := hv.parseStrict3_ok h
  ⟨by omega, e0, ep, nd⟩
theorem slot4 (hv : ValidSerializedInput s input accs ixLen) {e : UInt64} {a0 a1 a2 a3 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s' : SvmState} (h : parseStrict4 input e s = .ok (a0, a1, a2, a3, ix, pid) s') :
    Slot0 input accs ixLen a0 pid :=
  have ⟨_, _, e0, _, _, _, _, ep, nd, _⟩ := hv.parseStrict4_ok h
  ⟨by omega, e0, ep, nd⟩
/-- Close `SymFrame (OwnData ..) s t` after `svm_symexec`: all writes sit in the first `n` data bytes of slot 0,
    whose owner and data-length guards are in context. `p` is the `Slot0` fact of the handler's parse. -/
macro "own_done " n:num p:term : tactic => `(tactic| (
  obtain ⟨hk, e0, ep, nd⟩ := $p
  subst e0 ep
  first
    | exact (show _ = _ from by assumption) ▸ SymFrame.refl _ _
    | (refine own_frame (m := $n) (by assumption) hk nd (by assumption) (by assumption) (by decide) fun x => ?_
       rec_close)))
/-- `m` writes only program-owned data of real slots: on every valid serialized input with `room` stack bytes, a
    successful run preserves all memory at or above the stack pointer outside `OwnData`. -/
def HandlerFoot (room : Nat) (m : Ptr → SolanaM Unit) : Prop :=
  ∀ {input accs ixLen s t}, ValidSerializedInput s input accs ixLen → room ≤ s.stackSp.toNat →
    m input s = .ok () t → SymFrame (OwnData s input accs ixLen) s t

private theorem of_act {W : Ptr → Prop} {k : Nat} {α : Type} {m : SolanaM α} (h : ActFrame W k m)
    {s : SvmState} {r : α} {t : SvmState} (hr : k ≤ s.stackSp.toNat) (e : m s = .ok r t) :
    SymFrame W s t ∧ StackStep s t k :=
  let p := h s r t hr e
  ⟨p.toSymFrame, p.stack⟩

private theorem clockSlot_foot {r : UInt64} (hr : 40 ≤ s.stackSp.toNat) (h : getClockSlot s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 40 :=
  of_act (ActFrame.clockWrap fun _ _ => PureM.bind SvmPeel.PureOp.pureM fun _ => SvmPeel.PureOp.pureM) hr (by
    unfold LeanSVM.getClockSlot LeanSVM.getClock at h
    simpa only [bind_assoc] using h)

/-! ### Lift through `commitTx` -/
/-- Every funded account that exists before the transaction and is owned by another program is unchanged. -/
def ForeignKept (progId : Pubkey) (c c' : Chain) : Prop :=
  ∀ k a, c.accts k = some a → a.owner ≠ progId → a.lamports ≠ 0 → c'.accts k = some a
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
  {hCpi : VerifyCpiHandler} {sPost : SvmState} {room : Nat} {m : Ptr → SolanaM Unit}
/-- **Memory wall of a footprint**: after a successful run, a byte of account memory changed only if it is a data
    byte (within the serialized length) of a real non-duplicate slot whose account is owned by `progId`. -/
theorem _root_.Percolator.Verify.Promise6ProgRg.foot_mem (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) {x : UInt64}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (out : ∀ (j : Nat) (hj : j < metas.length),
      ((txAccSpecs c metas signers)[j]'(Nat.lt_of_lt_of_eq hj
        (txAccSpecs_length c metas signers).symm)).isDup = false →
      (c.acctOrEmpty (metas[j]'hj).key).owner = progId →
      ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 88)
        (c.acctOrEmpty (metas[j]'hj).key).data.size x) :
    sPost.mem x = (serializeTx c metas signers ix progId).mem x := by
  have fr := foot (serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId hCpi hB) hroom run
  refine fr.mem x ?_
  rintro (lt | ⟨j, hj, nd, own, hin⟩)
  · exact absurd lt (Nat.not_lt.mpr (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx))
  · have hj' : j < metas.length := by rwa [txAccSpecs_length] at hj
    obtain ⟨-, hi, -, -, ow, -, len, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj' nd
    have dp := dataPtr_toNat_of_lt (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    rw [serializeTxWithCpi_readPubkey, serializeTxWithCpi_readPubkey, ow,
      serializeTx_progId_eq c metas signers ix progId hB] at own
    refine out j hj' nd own ?_
    have sz : (UInt64.ofNat (c.acctOrEmpty (metas[j]'hj').key).data.size).toNat ≤
        (c.acctOrEmpty (metas[j]'hj').key).data.size := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    rw [serializeTxWithCpi_readU64, len, UInt64.toNat_sub, dp] at hin
    have := x.toNat_lt
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat]
    omega

/-- **Commit lift**: a successful transaction of a program with a `HandlerFoot` keeps each funded foreign account. -/
theorem HandlerFoot.kept (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix)
    (run : m ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) :
    ∀ k a, c.accts k = some a → a.owner ≠ progId → (metaIsWritable metas k = true → a.lamports ≠ 0) →
      (commitTx c metas signers sPost).accts k = some a := by
  intro k a hOld hOwn live
  refine commitTx_unchanged_of_not_dirtyKey_some c metas signers ix progId sPost
    (fun k => (c.acctOrEmpty k).owner = progId) hB (fun x hx hnd => ?_) ?_ hOld live
  · refine Promise6ProgRg.foot_mem foot hroom hB run hx fun j hj nd ow hin => hnd j hj nd ow ?_
    obtain ⟨-, hi, -⟩ := serializeTx_slot_info c metas signers ix progId hB hj nd
    simp only [inSpanNat, UInt64.toNat_add, UInt64.toNat_ofNat] at hin
    unfold inSlotFull inSpanNat
    omega
  · simp only [Chain.acctOrEmpty, hOld]
    exact hOwn
/-- The same as a `DispatchWaveAuto.TxPreserves` over every instruction of the program. -/
theorem HandlerFoot.txPreserves (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (progId : Pubkey) : TxPreserves progId (m ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  fun _ _ _ _ _ _ _ hB _ run k a h ow live => foot.kept hroom hB run k a h ow (fun _ => live)
/-- **Chain step**: `executeChainTxnWithCpi` keeps each funded foreign account. -/
theorem HandlerFoot.exec (foot : HandlerFoot room m) (hroom : room ≤ STACK_MEM_HI.toNat)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId m metas signers ix hCpi) :=
  (foot.txPreserves hroom progId).exec (fun _ _ _ _ h _ _ => h) trivial hB hPol

/-! ## `LimitMatcher` -/

open Percolator.LimitMatcher

/-! ### Book spans -/
/-- A write of `k` bytes at offset `c` of order slot `i < 8` stays inside the 896-byte book record. -/
theorem ord_rec {d i c x : Ptr} {k : Nat} (hi : i < MAX_ORDERS) (le : c.toNat + k ≤ 80)
    (h : WSpan (orderPtrAt d i + c) k x) : Rec d 896 x := by
  have i8 : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have e : orderPtrAt d i + c = d + (BookOff.ordersBase + i * BookOff.orderStride + c) := by
    simp only [orderPtrAt, UInt64.add_assoc]
  have n : (BookOff.ordersBase + i * BookOff.orderStride + c).toNat = 256 + 80 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.ordersBase, BookOff.orderStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
macro_rules | `(tactic| rec_span) => `(tactic| (
  with_reducible refine ord_rec ?_ ?_
  · first
      | assumption
      | exact And.left (by assumption)
  · decide))

/-! ### Kernels: every write stays in the book record -/
theorem clearOrderSlot_Foot {d i : Ptr} (hi : i < MAX_ORDERS) :
    ActFrame (Rec d 896) 0 (clearOrderSlot d i) := by
  unfold clearOrderSlot
  apply ActFrame.start
  case h => foot_go
  case hk => decide
theorem clearOrderSlot_foot {d i : Ptr} {s t : SvmState} (hi : i < MAX_ORDERS)
    (h : clearOrderSlot d i s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  of_act (clearOrderSlot_Foot hi) (Nat.zero_le _) h
theorem clearAll_Foot {d : Ptr} (i : UInt64) : ActFrame (Rec d 896) 0 (clearAllOrdersLoop d i) := by
  induction i using clearAllOrdersLoop.induct with
  | case1 i hi ih =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact ActFrame.bind (clearOrderSlot_Foot hi) fun _ => ih
  | case2 i hi =>
    rw [clearAllOrdersLoop]
    simp only [hi, ↓reduceDIte]
    exact ActFrame.pureOp _
theorem clearAll_foot {d i : Ptr} {s t : SvmState} (h : clearAllOrdersLoop d i s = .ok () t) :
    SymFrame (Rec d 896) s t ∧ StackStep s t 0 :=
  of_act (clearAll_Foot i) (Nat.zero_le _) h
theorem computeTrig_Foot {W : Ptr → Prop} {b : Bool} {m d l sl : UInt64} :
    ActFrame W 8 (computeTriggerExecPrice b m d l sl) := by
  unfold computeTriggerExecPrice
  apply ActFrame.start
  case h => foot_go
  case hk => decide
/-- The fill kernel, analysed structurally (each join point once). -/
theorem tryFill_Foot {d o q i c : Ptr} (hi : i < MAX_ORDERS) (hq : q.toNat + 16 ≤ 896) :
    ActFrame (Rec d 896) 24 (tryFillOrderSlot d o q i c) := by
  unfold tryFillOrderSlot
  apply ActFrame.start
  case h => foot_go [computeTrig_Foot]
  case hk => decide
theorem scan_Foot {d o q c : Ptr} (hq : q.toNat + 16 ≤ 896) (i : UInt64) :
    ActFrame (Rec d 896) (24 * (8 - i.toNat)) (scanAndFillSlotLoop d o q c i) := by
  induction i using scanAndFillSlotLoop.induct with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [tryFill_Foot hi hq, ih]
    case hk =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, MAX_ORDERS] at lt ⊢
      omega
  | case2 i hi =>
    rw [scanAndFillSlotLoop]
    simp only [hi, ↓reduceDIte]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)
theorem fillBatch_Foot {d p c k : Ptr} (hk : k ≤ MAX_LEGS) (i : UInt64) :
    ActFrame (Rec d 896) (192 * (k.toNat - i.toNat)) (fillBatchOffersLoop d p c i k) := by
  induction i using fillBatchOffersLoop.induct p k with
  | case1 i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have le := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h =>
      foot_go [scan_Foot (by
        simp only [UInt64.toNat_add, UInt64.toNat_mul, BookOff.quotesBase, UInt64.toNat_ofNat]
        omega) 0, ih]
    case hk =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat] at lt ⊢
      omega
  | case2 i hi =>
    rw [fillBatchOffersLoop]
    simp only [hi, ↓reduceDIte]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)
theorem fillBatch_foot {d p c k : Ptr} {s t : SvmState} (hk : k ≤ MAX_LEGS) (hr : 1536 ≤ s.stackSp.toNat)
    (h : fillBatchOffersLoop d p c 0 k s = .ok () t) : SymFrame (Rec d 896) s t ∧ StackStep s t 1536 :=
  of_act ((fillBatch_Foot hk 0).start (by
    have := UInt64.le_iff_toNat_le.mp hk
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this ⊢
    omega)) hr h
/-- The `SysvarInstructions` caller check is read-only. -/
theorem checkCaller_foot {a b l p q : Ptr} {s t : SvmState}
    (h : checkCallerIsPercolatorTradeWithMatcher a b l p q s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 := by
  have foot : ActFrame (fun _ => False) 0 (checkCallerIsPercolatorTradeWithMatcher a b l p q) := by
    unfold checkCallerIsPercolatorTradeWithMatcher
    apply ActFrame.start
    case h => foot_go
    case hk => decide
  exact of_act foot (Nat.zero_le _) h

/-! ### Handlers: every write is program-owned data of a real slot -/
theorem initBook_foot : HandlerFoot 0 handleInitBook := by
  intro input accs ixLen s t hv _ h
  unfold handleInitBook at h
  svm_symexec +split h
  all_goals own_done 896 slot4 hv hparse
theorem placeOrder_foot : HandlerFoot 0 handlePlaceOrder := by
  intro input accs ixLen s t hv _ h
  unfold handlePlaceOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem fillOrders_foot : HandlerFoot 2048 handleFillOrders := by
  intro input accs ixLen s t hv hr h
  unfold handleFillOrders at h
  svm_symexec +split h using [checkCaller_foot, fillBatch_foot]
  all_goals own_done 896 slot3 hv hparse
theorem cancelOrder_foot : HandlerFoot 0 handleCancelOrder := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelOrder at h
  svm_symexec +split h using [clearOrderSlot_foot]
  all_goals own_done 896 slot2 hv hparse
theorem cancelAll_foot : HandlerFoot 0 handleCancelAll := by
  intro input accs ixLen s t hv _ h
  unfold handleCancelAll at h
  svm_symexec +split h using [clearAll_foot]
  all_goals own_done 896 slot2 hv hparse
theorem crankTrailing_foot : HandlerFoot 40 handleCrankTrailing := by
  intro input accs ixLen s t hv hr h
  unfold handleCrankTrailing at h
  svm_symexec +split h using [clockSlot_foot]
  all_goals own_done 896 slot2 hv hparse

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `LimitMatcher.dispatch` (any opcode) writes only data of
    real slots owned by the matcher program itself. -/
theorem limitMatcher_dispatch_foot : HandlerFoot 2048 LimitMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold LimitMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact initBook_foot hv (Nat.zero_le _) h
  · exact placeOrder_foot hv (Nat.zero_le _) h
  · exact fillOrders_foot hv hr h
  · exact cancelOrder_foot hv (Nat.zero_le _) h
  · exact cancelAll_foot hv (Nat.zero_le _) h
  · exact crankTrailing_foot hv (by omega) h
/-- **Foreign-account preservation**: a successful `LimitMatcher` transaction commits every funded account
    owned by another program unchanged (`c'.accts k = c.accts k`). -/
theorem limitMatcher_foreign_kept (progId : Pubkey) :
    TxPreserves progId (LimitMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  limitMatcher_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: any `LimitMatcher` transaction, successful or reverted, keeps each funded foreign account. -/
theorem limitMatcher_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId LimitMatcher.dispatch metas signers ix hCpi) :=
  limitMatcher_dispatch_foot.exec (by decide) hB hPol

/-! ## `OracleAmmMatcher` -/

open Percolator.OracleAdapter Percolator.OracleAmmMatcher

/-! ### `sysSha256` & `verifyOracleAdapterPda` helpers -/
theorem sha_frame {v n o rc : UInt64} {s t : SvmState} (nw : o.toNat + 32 ≤ 2 ^ 64)
    (e : sysSha256 v n o s = .ok rc t) : SymFrame (WSpan o 32) s t ∧ StackStep s t 0 := by
  unfold sysSha256 at e
  split at e
  · cases e
  · cases e
    refine ⟨⟨fun x hx => ?_, Nat.le_refl _, rfl⟩, StackStep.refl _ _⟩
    have len := Sha256.hash_length (s.readSliceVec v n.toNat)
    refine SvmState.writeBytes_mem_outside s o _ x (len ▸ nw) ?_
    simp only [WSpan, not_or, len] at hx ⊢
    omega
private theorem verify_parts {a : AccountView} {m : Ptr} {s t : SvmState} (hr : 144 ≤ s.stackSp.toNat)
    (h : verifyOracleAdapterPda a m s = .ok () t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 144 ∧ CfgEq s t := by
  unfold verifyOracleAdapterPda at h
  svm_symexec +split h
  obtain ⟨rc, s', e₁, e₂⟩ := (bind_ok_iff _ _ _ _ _).mp h
  have := s.stackSp.toNat_lt
  have ⟨f, st⟩ := sha_frame (o := buf + 112) (by
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat]
    omega) e₁
  have hCfg : CfgEq s s' := by
    unfold sysSha256 at e₁
    split at e₁
    · cases e₁
    · cases e₁
      apply CfgEq.trans _ (CfgEq.writeBytes _ _ _)
      subst_vars
      exact CfgEq.refl _
  svm_symexec e₂
  subst hpost
  have st' := hstack.trans st
  refine ⟨(hframe.trans f).weaken_below fun x hx => Or.inl ?_, st', hCfg⟩
  have := x.toNat_lt
  revert hx
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals
    intro hx
    simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
    omega
theorem verify_foot {a : AccountView} {m : Ptr} {s t : SvmState} (hr : 144 ≤ s.stackSp.toNat)
    (h : verifyOracleAdapterPda a m s = .ok () t) : SymFrame (fun _ => False) s t ∧ StackStep s t 144 :=
  ⟨(verify_parts hr h).1, (verify_parts hr h).2.1⟩

theorem slot_rec {d i c x : Ptr} {k : Nat} (hi : i.toNat < 8) (le : c.toNat + k ≤ 184)
    (h : WSpan (d + AmmOff.slotsBase + i * AmmOff.slotStride + c) k x) : Rec d 1856 x := by
  have e : d + AmmOff.slotsBase + i * AmmOff.slotStride + c = d + (AmmOff.slotsBase + i * AmmOff.slotStride + c) := by
    simp only [UInt64.add_assoc]
  have n : (AmmOff.slotsBase + i * AmmOff.slotStride + c).toNat = 384 + 184 * i.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotsBase, AmmOff.slotStride, UInt64.toNat_ofNat]
    omega
  exact off_rec (by omega) (e ▸ h)
theorem mkt_rec {d i x : Ptr} (hi : i.toNat < 8) (h : WSpan (d + (AmmOff.allowedMarkets + i * 8)) 8 x) :
    Rec d 1856 x :=
  off_rec (by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.allowedMarkets, UInt64.toNat_ofNat]
    omega) h
macro_rules | `(tactic| rec_span) => `(tactic| first
  | (with_reducible refine slot_rec (by assumption) ?_
     decide)
  | with_reducible exact mkt_rec (by assumption))

section Kernels
variable {W : Ptr → Prop} {d : Ptr}
theorem rewards_Foot {a f e c : UInt64} : ActFrame (Rec d 1856) 8 (updateAmmRewardCounters d a f e c) := by
  unfold updateAmmRewardCounters
  apply ActFrame.start
  case h => foot_go
  case hk => decide
theorem persist_Foot {i dc a v : UInt64} {sd : UInt8} (hi : i.toNat < 8) :
    ActFrame (Rec d 1856) 0 (persistAmmInvLegacy (d + AmmOff.slotsBase + i * AmmOff.slotStride) dc a v sd) := by
  unfold persistAmmInvLegacy
  apply ActFrame.start
  case h => foot_go
  case hk => decide
theorem imCap_Foot {a b c e f g : UInt64} : ActFrame W 16 (requireAmmImEntryCap a b c e f g) := by
  unfold requireAmmImEntryCap
  apply ActFrame.start
  case h => foot_go
  case hk => decide
theorem sumCorr_Foot {f : Ptr} {m n : UInt64} {g sd : UInt8} (i acc : UInt64) :
    ActFrame W 0 (sumCorrGroupMmSideLoop d f m n g sd i acc) := by
  induction i, acc using sumCorrGroupMmSideLoop.induct d f m n g sd
  case case3 i acc hi =>
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    exact ActFrame.pureOp _
  all_goals
    rename_i hi _ ih
    rw [sumCorrGroupMmSideLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [ActFrame.of_pureM (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), ih _]
    case hk => decide
theorem noDup_Foot {m n : UInt64} (j : UInt64) : ActFrame W 0 (checkNoDupMarketLoop d m j n) := by
  induction j using checkNoDupMarketLoop.induct n with
  | case1 j hj ih =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [ih]
    case hk => decide
  | case2 j hj =>
    rw [checkNoDupMarketLoop]
    simp only [hj, ↓reduceDIte]
    exact ActFrame.pureOp _
theorem feed_Foot {a : AccountView} {k o f : Ptr} {ft : UInt8} {pin st : Bool} {age sl ts : UInt64} :
    ActFrame W 0 (parseOracleFeed a k o f ft pin st age sl ts) := by
  unfold parseOracleFeed scaleU128ToE6 scaleU64ToE6Ceil scaleU64ToE6 divU128By64Ceil divU128By64
  apply ActFrame.start
  case h => foot_go
  case hk => decide
private theorem clock_Act : ActFrame W 40 getClockSlotAndTs := by
  unfold getClockSlotAndTs
  simpa only [bind_assoc] using ActFrame.clockWrap (W := W) fun _ _ =>
    PureM.bind SvmPeel.PureOp.pureM fun _ => PureM.bind SvmPeel.PureOp.pureM fun _ =>
      PureM.bind SvmPeel.PureOp.pureM fun _ => SvmPeel.PureOp.pureM
private theorem verify_Act {a : AccountView} {m : Ptr} : ActFrame W 144 (verifyOracleAdapterPda a m) :=
  ActFrame.of_parts fun _ _ _ hr h =>
    have ⟨f, st, cfg⟩ := verify_parts hr h
    ⟨f.weaken fun _ => False.elim, st, cfg⟩
theorem body_Foot {f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8}
    (hi : ms.toNat < 8) : ActFrame (Rec d 1856) 512
      (oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir) := by
  unfold oracleAmmQuoteBody requireAmmExitOpen
  apply ActFrame.start
  case h =>
    foot_go [ActFrame.of_pureM (TypedOracleAmmSpecs.pure_findPflLegSlotLoop _ _ _), clock_Act, feed_Foot, imCap_Foot,
      sumCorr_Foot _ _, rewards_Foot, persist_Foot hi]
  case hk => decide
theorem seed_Foot {a p : AccountView} : ActFrame (Rec d 1856) 0 (seedAmmMinEquity d a p) := by
  unfold seedAmmMinEquity
  apply ActFrame.start
  case h => foot_go
  case hk => decide
theorem initLoop_Foot {ix pk : Ptr} {n : UInt64} (hn : n.toNat ≤ 8) (a : AccountView) (i : UInt64) :
    ActFrame (Rec d 1856) (144 * (n.toNat - i.toNat)) (initAmmMarketsLoop d ix pk a i n) := by
  induction a, i using initAmmMarketsLoop.induct n with
  | case1 a i hi ih =>
    have lt := UInt64.lt_iff_toNat_lt.mp hi
    have i8 : i.toNat < 8 := by omega
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    apply ActFrame.start
    case h => foot_go [ih _, verify_Act, noDup_Foot _]
    case hk =>
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat, Nat.zero_add, Nat.max_self] at lt ⊢
      omega
  | case2 a i hi =>
    rw [initAmmMarketsLoop]
    simp only [hi, ↓reduceDIte]
    exact (ActFrame.pureOp _).start (Nat.zero_le _)
end Kernels

theorem reqExit_foot : HandlerFoot 40 handleRequestAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleRequestAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [clockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem cancelExit_foot : HandlerFoot 40 handleCancelAmmExit := by
  intro input accs ixLen s t hv hr h
  unfold handleCancelAmmExit checkAmmExitAuth at h
  svm_symexec +split h using [clockSlot_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem findMkt_foot {d m i c r : UInt64} {s t : SvmState} (h : findAmmMarketSlotLoop d m i c s = .ok r t) :
    SymFrame (fun _ => False) s t ∧ StackStep s t 0 :=
  of_act (ActFrame.of_pureM (TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d m i c)) (Nat.zero_le _) h
theorem body_foot {d f : Ptr} {fa : AccountView} {rs mid mq mp mm ms na : UInt64} {mo tl ir : UInt8} {s t : SvmState}
    (hi : ms < na) (hn : na ≥ 1 ∧ na ≤ MAX_LEGS) (hr : 512 ≤ s.stackSp.toNat)
    (h : oracleAmmQuoteBody d (d + AmmOff.slotsBase + ms * AmmOff.slotStride) f fa rs mid mq mp mm ms na mo tl ir s =
      .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 512 :=
  of_act (body_Foot (by
    have := UInt64.lt_iff_toNat_lt.mp hi
    have := UInt64.le_iff_toNat_le.mp hn.2
    simp only [MAX_LEGS, UInt64.toNat_ofNat] at this
    omega)) hr h
theorem quote_foot : HandlerFoot 512 handleOracleAmmQuote := by
  intro input accs ixLen s t hv hr h
  unfold handleOracleAmmQuote at h
  svm_symexec +split h using [findMkt_foot, body_foot]
  all_goals own_done 1856 slot3 hv hparse
theorem seed_foot {d : Ptr} {a p : AccountView} {s t : SvmState} (h : seedAmmMinEquity d a p s = .ok () t) :
    SymFrame (Rec d 1856) s t ∧ StackStep s t 0 :=
  of_act seed_Foot (Nat.zero_le _) h
theorem initLoop_foot {d ix pk : Ptr} {a : AccountView} {n : UInt64} {pa : UInt8} {s t : SvmState}
    (hn : (pa ≤ 1 ∧ n ≥ 1) ∧ n ≤ MAX_LEGS) (hr : 1152 ≤ s.stackSp.toNat)
    (h : initAmmMarketsLoop d ix pk a 0 n s = .ok () t) : SymFrame (Rec d 1856) s t ∧ StackStep s t 1152 := by
  have le := UInt64.le_iff_toNat_le.mp hn.2
  simp only [MAX_LEGS, UInt64.toNat_ofNat] at le
  exact of_act ((initLoop_Foot le a 0).start (by
    simp only [UInt64.toNat_ofNat]
    omega)) hr h
/-- Slot 0 of an input parsed by `parseIxOnly`, once the handler checked the count and the non-duplicate marker. -/
theorem slotIx {input : Ptr} {accs : List SerializedAccSpec} {ixLen n : UInt64} {a0 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s s' : SvmState} (hv : ValidSerializedInput s input accs ixLen)
    (h : parseIxOnly input s = .ok (n, a0, ix, pid) s') (hn : n ≥ 6) (m0 : s.readU8 a0 = ABI.nonDupMarker) :
    Slot0 input accs ixLen a0 pid := by
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hk : 0 < accs.length := Nat.pos_of_ne_zero fun e => absurd (e ▸ hn) (by decide)
  exact ⟨hk, rfl, rfl, nonDup_of_marker_on_validInput hv hk m0⟩
theorem init_foot : HandlerFoot 2048 handleInitOracleAmm := by
  intro input accs ixLen s t hv hr h
  unfold handleInitOracleAmm ammPubkeyIsZero ammOptIxU64 at h
  svm_symexec +split h using [clockSlot_foot, seed_foot, initLoop_foot]
  all_goals own_done 1856 slotIx hv hparse hreq.1 hreq_1.1.1

/-! ### Dispatch and account-database headlines -/
/-- **Compiled dispatch footprint**: every successful `OracleAmmMatcher.dispatch` (any opcode) entered with at
    least 2,048 bytes of stack room changes, at or above the entry stack pointer, only data of real slots owned by
    the matcher program itself. Memory below the entry stack pointer is exempt. -/
theorem oracleAmm_dispatch_foot : HandlerFoot 2048 OracleAmmMatcher.dispatch := by
  intro input accs ixLen s t hv hr h
  unfold OracleAmmMatcher.dispatch at h
  svm_symexec h
  svm_dispatch_cases h
  · exact init_foot hv hr h
  · exact quote_foot hv (by omega) h
  · exact reqExit_foot hv (by omega) h
  · exact cancelExit_foot hv (by omega) h
/-- **Foreign-account preservation**: under `AgaveTxBounds` and `CpiPolicyAgave` (both hypotheses of `TxPreserves`.
    `HandlerFoot.kept` needs only the first), a successful `OracleAmmMatcher` transaction commits every
    funded account owned by another program unchanged. -/
theorem oracleAmm_dispatch_foreign_kept (progId : Pubkey) :
    TxPreserves progId (OracleAmmMatcher.dispatch ACC_MEM_LO) (fun _ => True) (fun _ => ForeignKept progId) :=
  oracleAmm_dispatch_foot.txPreserves (by decide) progId
/-- **Chain step**: ASSUMING `AgaveTxBounds c metas signers ix` and `CpiPolicyAgave progId hCpi`, any
    `OracleAmmMatcher` transaction, successful or reverted, keeps each funded foreign account. -/
theorem oracleAmm_exec_foreign_kept {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) :
    ForeignKept progId c (executeChainTxnWithCpi c progId OracleAmmMatcher.dispatch metas signers ix hCpi) :=
  oracleAmm_dispatch_foot.exec (by decide) hB hPol

end Percolator.Verify.PromiseCompanionFootprints
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCompanionFootprints."
