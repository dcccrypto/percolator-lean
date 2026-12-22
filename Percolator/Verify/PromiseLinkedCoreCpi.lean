import LeanSVM.Verify.CpiHeader
import LeanSVM.Verify.CalleeLinkDepth
import LeanSVM.Verify.CpiSlotEffect
import LeanSVM.Verify.CpiCommitAuto
import Percolator.Verify.AbstractCompanionSuite
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.Verify.AbstractVaultSpecsCollateral

/-!
# Linked CPI into the compiled Core program (issue 176)

A successful `linkedCore` call registered to `Core.dispatch` yields a `CoreCpiRun` on the marshalled input.
The opcode and the callee bytes come from caller memory. The proposed writeback preserves bytes outside
the writable infos. `linked_core_withdraw_allowed` needs only the withdrawal contract's own premises.

With funded accounts, distinct keys, geometry and a nested token handler satisfying `CpiPolicyAgave`,
`linked_core_cash` also proves the insurance or buffer credit or debit and preservation of the market's
fronted insurance and status. `linked_core_cash_writeback` carries this through the signed invocation
for a writable Core-owned market. `CashEffect.commit` lifts the result when the caller frames the market
and preserves its owner and length. `debit_headers` proves the market and classic SPL destination survive
writeback. `PromiseInsBufWithdrawCpi.withdraw_cpi_settled` proves the caller frame and commits all four effects.
These implications do not guarantee a call can succeed. At nested depth zero the token CPI fails.
-/

namespace Percolator.Verify.PromiseLinkedCoreCpi

open LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.CalleeLinkDepth
open Percolator Percolator.Core.VaultOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractCompanionSuite Percolator.Verify.AbstractInsuranceSpecs

/-- Callee instruction-data pointer of a marshalled CPI. -/
abbrev calleeIx (mem : UInt64 → UInt8) (inv : CpiInvocation) : Ptr :=
  afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) + 8

/-- Callee data pointer of resolved account `i` of a marshalled CPI. -/
abbrev calleeData (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) i)

/-- Memory component of the depth-indexed linked handler with at least one level of budget. -/
abbrev linkedCore (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) : VerifyCpiHandler :=
  fun m i => (depthCpiFullHandler reg (d + 1) fb stack linked m i).1

/-- The handler the callee `pid` itself calls for its own CPIs: one level less, `pid` pushed on the stack. -/
abbrev nested (reg : ProgramRegistry) (d : Nat) (fb : VerifyCpiFullHandler) (stack : List Pubkey)
    (linked : List (List UInt8)) (pid : Pubkey) (inv : CpiInvocation) : VerifyCpiFullHandler :=
  depthCpiFullHandler reg d fb (pid :: if stack.isEmpty then [bytesToPubkey inv.callerProgramId] else stack) linked

/-- One successful linked CPI into Core: `cs` is exactly the callee state marshalled from the caller's memory
    with nested handler `inner`, `cs'` the state after the compiled `Core.dispatch`, `o` the handler that ran. -/
structure CoreCpiRun (pid : Pubkey) (inner : VerifyCpiFullHandler) (linked : List (List UInt8))
    (mem proposed : UInt64 → UInt8) (inv : CpiInvocation) (cs cs' : SvmState) (o : LiveOp) : Prop where
  marshal : marshalCpiCalleeStateWith pid mem inv (fun m i => (inner m i).1) linked (fun m i => (inner m i).2) =
    some cs
  input : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs mem inv) inv.dataLen
  run : Core.dispatch ACC_MEM_LO cs = .ok () cs'
  dataBytes : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
    resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
    ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
      cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k)
  ixBytes : ∀ k : Nat, k < inv.dataLen.toNat →
    cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k)
  opcode : 1 ≤ inv.dataLen.toNat ∧ o.code = mem inv.dataPtr
  handler : o.handler ACC_MEM_LO cs = .ok () cs'
  collateral : o = .withdrawCollateral → CollateralSigner ACC_MEM_LO cs cs'
  insurance : o = .withdrawInsurance → InsuranceSigner ACC_MEM_LO cs cs'
  buffer : o = .withdrawBuffer → BufferSigner ACC_MEM_LO cs cs'
  writeback : proposed = commitCpiCalleeWritable mem inv cs'

variable {reg : ProgramRegistry} {pid : Pubkey} {d : Nat} {fb inner : VerifyCpiFullHandler}
  {stack : List Pubkey} {linked : List (List UInt8)} {mem proposed : UInt64 → UInt8} {inv : CpiInvocation}

/-- A successful linked CPI into Core executed the compiled `Core.dispatch` on the marshalled accounts,
    opcode and instruction bytes, and proposes exactly the committed writeback of that run. -/
theorem linked_core_cpi_run (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) :
    isIndirectReentrancy inv stack pid = false ∧
      ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o := by
  have hKey : memReadPubkey mem inv.progKeyPtr = pid := isProgInv_eq_of_both ⟨rfl, rfl, rfl, rfl⟩ hProg
  obtain ⟨hNoR, cs, cs', hM, hRun, hProp, -⟩ :=
    depthCpiFullHandler_callee_ok reg d fb stack linked mem proposed inv Core.dispatch (hKey ▸ hReg) hOk
  rw [hKey] at hNoR hM
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨o, _, _, _, _, hp, hop, hH, hC, hI, _, hB⟩ := core_outflow_ops_exhaustive.2 hRun
  obtain ⟨_, _, _, _, _, _, hp', hLen, _⟩ := dispatch_ok_exists_op hRun
  rw [hv.parseIxOnly_valid] at hp hp'
  cases hp
  cases hp'
  have hBytes : ∀ k : Nat, k < inv.dataLen.toNat →
      cs.mem (calleeIx mem inv + UInt64.ofNat k) = mem (inv.dataPtr + UInt64.ofNat k) :=
    fun _ hk => marshalCpiCalleeState_ix_byte hM hk
  replace hLen : 1 ≤ inv.dataLen.toNat := hLen
  have h0 : cs.mem (calleeIx mem inv) = mem inv.dataPtr := by simpa [u64_add_0] using hBytes 0 (by omega)
  have hData : ∀ (resolved : List CpiAccountInfo) (i : Nat) (hi : i < resolved.length) (spec : SerializedAccSpec),
      resolveCpiInfos mem inv = some resolved → (cpiCalleeAccSpecs mem inv)[i]? = some spec → spec.isDup = false →
      ∀ k : Nat, k < (resolved[i]'hi).dataLen.toNat →
        cs.mem (calleeData mem inv i + UInt64.ofNat k) = mem ((resolved[i]'hi).dataPtr + UInt64.ofNat k) := by
    intro resolved i hi spec hRes hs hnd k hk
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hs
    exact marshalCpiCalleeState_data_byte hM hRes hi hnd hk
  exact ⟨hNoR, cs, cs', o, hM, hv, hRun, hData, hBytes, ⟨hLen, hop.symm.trans h0⟩, hH, hC, hI,
    hB, hProp⟩

/-- Withdraw opcodes and the market cash word each one debits. -/
def WithdrawOp (op : UInt8) (off : UInt64) : Prop :=
  (op = IxOp.withdrawInsurance ∧ off = MktOff.insurance) ∨ (op = IxOp.withdrawBuffer ∧ off = MktOff.buffer)

theorem code_inj {o p : LiveOp} (h : o.code = p.code) : o = p := by
  revert h
  cases o
  all_goals cases p
  all_goals decide

/-- The opcode byte the caller wrote selects the compiled handler that ran: for the Core CPIs of
    `InsuranceModule` (8, 9, 24, 25) and `PercolatorVault` (6, 7), `p.handler` is the named `VaultOps` handler. -/
theorem linked_core_cpi_handler (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (p : LiveOp)
    (hOp : mem inv.dataPtr = p.code) :
    ∃ cs cs', CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' p := by
  obtain ⟨-, cs, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  cases code_inj (run.opcode.2.trans hOp)
  exact ⟨cs, cs', run⟩

/-- The callee's amount word and market word are the caller's: instruction bytes `1..9` and the data of the
    account resolved for meta 1, which the strict seven-account parse placed in callee slot 1. -/
theorem callee_words {cs cs' : SvmState} {o : LiveOp} (run : CoreCpiRun pid inner linked mem proposed inv cs cs' o)
    {dex subject auth dest mint vault tok : AccountView} {ix : LeanSVM.ByteSlice} {prog : Ptr}
    (hU : VaultTransferAccs.unpack ACC_MEM_LO cs = .ok (dex, subject, auth, dest, mint, vault, tok, ix, prog) cs)
    (hLen : inv.dataLen = 9) {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    {off : UInt64} (hOff : off.toNat + 8 ≤ info.dataLen.toNat) :
    cs.readU64 (ix.ptr + 1) = memReadU64 mem (inv.dataPtr + 1) ∧
      cs.readU64 (subject.dataPtr + off) = memReadU64 mem (info.dataPtr + off) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hp, hPure⟩ := (bind_ok_iff ..).mp hU
  obtain ⟨-, h7, -, rfl, -, -, -, -, -, rfl, -, -, hNd, -⟩ := run.input.parseStrict7_ok hp
  obtain ⟨hTup, -⟩ := (pure_ok_iff ..).mp hPure
  cases hTup
  cases hRes : resolveCpiInfos mem inv with
  | none => simp [cpiCalleeAccSpecs, hRes] at h7
  | some resolved =>
    have hl := cpiCalleeAccSpecs_length hRes
    have hr : 1 < resolved.length := by omega
    have hm : 1 < (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat).length := by
      rw [decodeCpiMetas_length, ← resolveCpiInfos_length hRes]
      exact hr
    have hGet := resolveCpiInfos_getElem hRes hm hr
    simp only [cpiMetaInfo, List.getElem?_eq_getElem hm, Option.bind_some, hGet, Option.some.injEq] at hInfo
    subst hInfo
    have h9 : inv.dataLen.toNat = 9 := congrArg UInt64.toNat hLen
    rw [← memReadU64_eq_readU64, ← memReadU64_eq_readU64]
    exact ⟨word_of_bytes (off := 1) fun k hk => run.ixBytes (1 + k) (by omega),
      word_of_bytes fun k hk => run.dataBytes resolved 1 hr _ hRes (List.getElem?_eq_getElem (by omega)) hNd
        (off.toNat + k) (by omega)⟩

/-- `WithdrawInsurance` (9) and `WithdrawBuffer` (25) through the linked handler: the compiled Core guard
    `amount <= cash` holds on the caller's own instruction and market words. This is the `allowed` conjunct
    of `CoreWithdrawCpiContract` for the real handler, with that contract's premises and nothing else. -/
theorem linked_core_withdraw_allowed {op : UInt8} {off : UInt64} (hW : WithdrawOp op off)
    (hReg : reg pid = some Core.dispatch)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    (hProg : isProgInv pid mem inv) (hLen : inv.dataLen = 9) (hOp : mem inv.dataPtr = op)
    {info : CpiAccountInfo} (hInfo : cpiMetaInfo mem inv 1 = some info)
    (hSz : MktOff.size.toNat ≤ info.dataLen.toNat) :
    Kit.debit.allowed (memReadU64 mem (info.dataPtr + off)) (memReadU64 mem (inv.dataPtr + 1)) := by
  rcases hW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawInsurance hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.insurance rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.insurance) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe
  · obtain ⟨_, _, run⟩ := linked_core_cpi_handler hReg hProg hOk .withdrawBuffer hOp
    obtain ⟨_, _, _, _, _, _, _, _, _, hU, -, -, -, -, hLe, -⟩ := run.buffer rfl
    obtain ⟨hA, hC⟩ := callee_words run hU hLen hInfo (off := MktOff.buffer) (Nat.le_trans (by decide) hSz)
    exact hC ▸ hA ▸ UInt64.le_iff_toNat_le.mp hLe

/-- Under the account-info geometry `geom` (as produced by `CpiSlotsGeom.of_expected`) AND distinct resolved keys
    `hNd`, every word of a writable resolved account `i` is the caller's word on entry to the callee and the
    callee's word in the proposed memory. A caller-side statement about such a word is therefore a statement
    about the compiled `Core.dispatch` run from `cs` to `cs'`. -/
theorem linked_core_slot_words (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    {resolved : List CpiAccountInfo} {views : List AccountView} (hRes : resolveCpiInfos mem inv = some resolved)
    (hNd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    {i : Nat} (hi : i < resolved.length) (hWr : cpiMetaAllowsWrite mem inv (resolved[i]'hi) = true) :
    ∃ cs cs' o, CoreCpiRun pid (nested reg d fb stack linked pid inv) linked mem proposed inv cs cs' o ∧
      ∀ off : UInt64, off.toNat + 8 ≤ (resolved[i]'hi).dataLen.toNat →
        cs.readU64 (calleeData mem inv i + off) = memReadU64 mem ((resolved[i]'hi).dataPtr + off) ∧
        memReadU64 proposed ((resolved[i]'hi).dataPtr + off) = cs'.readU64 (calleeData mem inv i + off) := by
  obtain ⟨-, cs, cs', o, run⟩ := linked_core_cpi_run hReg hProg hOk
  refine ⟨cs, cs', o, run, fun off hOff => ⟨?_, ?_⟩⟩
  · rw [← memReadU64_eq_readU64]
    exact word_of_bytes fun k hk => run.dataBytes resolved i hi _ hRes (resolvedSpec hRes hi)
      (CpiCommitAuto.specs_nonDup_of_nodup hNd i hi) (off.toNat + k) (by omega)
  · rw [run.writeback]
    exact CpiCommitAuto.commitCpiCalleeWritable_slot_data_u64 hRes hNd geom hi hWr hOff

/-- Caller bytes outside every writable info's owner, length, data and lamports fields are unchanged. -/
theorem linked_core_cpi_frame (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed)) (x : UInt64)
    (hOut : ∀ info ∈ cpiInfoPool inv, cpiMetaAllowsWrite mem inv info = true →
      ¬ inSpanNat info.ownerPtr 32 x ∧ ¬ inSpanNat (info.infoPtr + 16) 8 x ∧
      ¬ inSpanNat (info.lamportsPtr + 8) 8 x ∧ ¬ inSpanNat info.dataPtr info.dataLen.toNat x ∧
      ¬ inSpan info.lamportsPtr 8 x) : proposed x = mem x := by
  obtain ⟨-, _, cs', _, run⟩ := linked_core_cpi_run hReg hProg hOk
  rw [run.writeback]
  exact commitCpiCalleeWritable_preserves_outside mem inv cs' x (fun i hi hw => (hOut i hi hw).1)
    (fun i hi hw => (hOut i hi hw).2.1) (fun i hi hw => (hOut i hi hw).2.2.1) (fun i hi hw => (hOut i hi hw).2.2.2.1)
    (fun i hi hw => (hOut i hi hw).2.2.2.2)

open LeanSVM.Verify.LinkedCpiAuto Percolator.Verify.AbstractVaultSpecs

/-- Each market cash instruction determines both the balance it touches and the checked arithmetic. -/
inductive CashOp : LiveOp → UInt64 → Kit.CashChange → Prop
  | fund : CashOp .depositInsurance MktOff.insurance Kit.credit
  | draw : CashOp .withdrawInsurance MktOff.insurance Kit.debit
  | add : CashOp .depositBuffer MktOff.buffer Kit.credit
  | take : CashOp .withdrawBuffer MktOff.buffer Kit.debit

/-- Existing writable accounts are funded and each native token account retains a reserve. -/
abbrev CalleeFunds (mem : Ptr → UInt8) (inv : CpiInvocation) : Prop :=
  ExitViewAuto.TransferFunds (calleeViewChain mem inv) (calleeViewMetas mem inv)

private theorem CoreCpiRun.view {cs t o} (run : CoreCpiRun pid inner linked mem proposed inv cs t o)
    (policy : CpiPolicyAgave pid (fun m i => (inner m i).1)) :
    AgaveTxBounds (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv)
      (calleeViewIx mem inv) ∧ CpiPolicyAgave pid cs.cpiHandler ∧
    withFrame cs (serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid cs.cpiHandler) = cs := by
  have hm := run.marshal
  obtain ⟨bounds, same⟩ := marshalCpiCalleeStateWith_view hm
  have pol : CpiPolicyAgave pid cs.cpiHandler := by
    unfold marshalCpiCalleeStateWith at hm
    split at hm
    · cases hm
      exact policy
    · contradiction
  exact ⟨bounds, pol, (congrArg (withFrame cs) same.symm).trans (CpiReadback.restore cs)⟩

private theorem calleePtr {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved)
    (i : Nat) : calleeData mem inv i = AccountView.dataPtr (accPtr ACC_MEM_LO
      (txAccSpecs (calleeViewChain mem inv) (calleeViewMetas mem inv) (calleeViewSigners mem inv)) i) := by
  unfold calleeData
  rw [← canonSpec_accPtr, ← calleeView_canon res, canonSpec_accPtr]

private theorem market_change {cs t : SvmState} {o : LiveOp} {off : UInt64} {ch : Kit.CashChange}
    (run : CoreCpiRun pid inner linked mem proposed inv cs t o) (which : CashOp o off ch)
    (funds : CalleeFunds mem inv)
    (policy : CpiPolicyAgave pid (fun m i => (inner m i).1)) (ne : pid ≠ splToken2022ProgId)
    {resolved : List CpiAccountInfo} (res : resolveCpiInfos mem inv = some resolved) :
    let p := calleeData mem inv 1
    let amt := byteArrayReadU64 (calleeViewIx mem inv) 1
    0 < amt ∧ ch.allowed (cs.readU64 (p + off)) amt ∧
      t.readU64 (p + off) = ch.update (cs.readU64 (p + off)) amt ∧
      t.readU64 (p + MktOff.insFronted) = cs.readU64 (p + MktOff.insFronted) ∧
      t.readU8 (p + MktOff.status) = cs.readU8 (p + MktOff.status) := by
  let base := serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
    (calleeViewSigners mem inv) (calleeViewIx mem inv) pid cs.cpiHandler
  obtain ⟨bounds, pol, restore⟩ := run.view policy
  change withFrame cs base = cs at restore
  have spec := marketTransfers (post := t) bounds pol ne funds cs
  have handler := run.handler
  rw [← restore] at handler
  dsimp only
  rw [calleePtr res, ← restore]
  have words (p) : base.readU64 p = (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid).readU64 p := rfl
  have byte (p) : (withFrame cs base).readU8 p = (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid).readU8 p := rfl
  simp only [frameWord, words, byte]
  cases which
  case' fund => obtain ⟨b, _, pos, _, _, _, pre, post, ok, _⟩ := spec.creditInsurance handler
  case' add => obtain ⟨b, _, pos, _, _, _, pre, post, ok, _⟩ := spec.creditBuffer handler
  case' fund | add =>
    have h : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
    rw [h] at ok
  case' draw => obtain ⟨b, _, _, _, _, pos, ok, _, _, _, post⟩ := spec.insurance handler
  case' take => obtain ⟨b, _, _, _, _, pos, ok, _, _, _, post⟩ := spec.buffer handler
  all_goals
    have m : Market.read t (b.dataPtr 1) = _ := post.stateRead
    refine ⟨pos, ok, ?_, congrArg Market.insFronted m, congrArg Market.status m⟩
  case fund | draw => exact congrArg Market.insurance m
  case add | take => exact congrArg Market.buffer m

/-- Cash changes, fronted insurance and status measured at the same market address. -/
def CashEffect (ch : Kit.CashChange) (off p amt : UInt64) (mem proposed : Ptr → UInt8) : Prop :=
    0 < amt ∧ ch.allowed (memReadU64 mem (p + off)) amt ∧
      memReadU64 proposed (p + off) = ch.update (memReadU64 mem (p + off)) amt ∧
      memReadU64 proposed (p + MktOff.insFronted) = memReadU64 mem (p + MktOff.insFronted) ∧
      proposed (p + MktOff.status) = mem (p + MktOff.status)

/-- The proposed market writeback before the runtime applies CPI privileges. -/
theorem linked_core_cash {op : LiveOp} {off : UInt64} {ch : Kit.CashChange} (which : CashOp op off ch)
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid mem inv)
    (hOk : linkedCore reg d fb stack linked mem inv = (0, proposed))
    (ne : pid ≠ splToken2022ProgId) (funds : CalleeFunds mem inv)
    (policy : CpiPolicyAgave pid (fun m i => (nested reg d fb stack linked pid inv m i).1))
    (len : inv.dataLen = 9) (fit : inv.dataPtr.toNat + 9 ≤ 2 ^ 64) (tag : mem inv.dataPtr = op.code)
    {resolved : List CpiAccountInfo} {views : List AccountView} (res : resolveCpiInfos mem inv = some resolved)
    (nd : (resolved.map (cpiInfoKey mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    (hi : 1 < resolved.length) (wr : cpiMetaAllowsWrite mem inv resolved[1] = true)
    (size : MktOff.size.toNat ≤ resolved[1].dataLen.toNat) :
    CashEffect ch off resolved[1].dataPtr (memReadU64 mem (inv.dataPtr + 1)) mem proposed := by
  obtain ⟨s, t, o, run, words⟩ := linked_core_slot_words hReg hProg hOk res nd geom hi wr
  have change := market_change run ((code_inj (run.opcode.2.trans tag)).symm ▸ which) funds policy ne res
  have amt : byteArrayReadU64 (calleeViewIx mem inv) 1 = memReadU64 mem (inv.dataPtr + 1) :=
    byteArrayReadU64_readByteArray { SvmState.empty with mem := mem } inv.dataPtr inv.dataLen.toNat 1
      (len ▸ by decide) fit
  have fits : off.toNat + 8 ≤ MktOff.size.toNat := by
    cases which
    all_goals decide
  obtain ⟨cash, write⟩ := words off (Nat.le_trans fits size)
  obtain ⟨front, after⟩ := words MktOff.insFronted (Nat.le_trans (by decide) size)
  unfold CashEffect
  dsimp only at change ⊢
  rw [amt, cash, front] at change
  refine ⟨change.1, change.2.1, write.trans change.2.2.1, after.trans change.2.2.2.1, ?_⟩
  have pos : MktOff.status.toNat < resolved[1].dataLen.toNat := Nat.lt_of_lt_of_le (by decide) size
  rw [run.writeback]
  exact ((CpiCommitAuto.commitCpiCalleeWritable_slot_readback res nd geom hi wr (cs' := t)).2.2.2.2 _ pos).trans
    (change.2.2.2.2.trans (run.dataBytes resolved 1 hi _ res (resolvedSpec res hi)
      (CpiCommitAuto.specs_nonDup_of_nodup nd 1 hi) _ pos))

/-- These withdrawals pay the instruction amount into the same destination slot. -/
inductive Payout : LiveOp → Prop
  | collateral : Payout .withdrawCollateral
  | insurance : Payout .withdrawInsurance
  | buffer : Payout .withdrawBuffer

private theorem payout_credit {cs t : SvmState} {op : LiveOp}
    (run : CoreCpiRun pid inner linked mem proposed inv cs t op) (pay : Payout op)
    (funds : CalleeFunds mem inv) (policy : CpiPolicyAgave pid (fun m i => (inner m i).1))
    (ne : pid ≠ splToken2022ProgId) {resolved} (res : resolveCpiInfos mem inv = some resolved)
    (nd : (resolved.map (cpiInfoKey mem)).Nodup) (hi : 3 < resolved.length)
    (wr : cpiMetaAllowsWrite mem inv resolved[3] = true)
    (token : ∀ j : 6 < (calleeViewMetas mem inv).length, ((calleeViewMetas mem inv)[6]'j).key = splTokenProgId) :
    let amt := byteArrayReadU64 (calleeViewIx mem inv) 1
    let p := calleeData mem inv 3 + 64
    0 < amt ∧ (cs.readU64 p).toNat + amt.toNat = (t.readU64 p).toNat ∧
      CpiHeader.Live t (accPtr ACC_MEM_LO (cpiCalleeAccSpecs mem inv) 3)
        (memReadPubkey mem resolved[3].ownerPtr) resolved[3].dataLen.toNat := by
  let base := serializeTxWithCpi (calleeViewChain mem inv) (calleeViewMetas mem inv)
    (calleeViewSigners mem inv) (calleeViewIx mem inv) pid cs.cpiHandler
  obtain ⟨bounds, pol, restore⟩ := run.view policy
  change withFrame cs base = cs at restore
  have spec := marketTransfers (post := t) bounds pol ne funds cs
  have handler := run.handler
  rw [← restore] at handler
  dsimp only
  rw [calleePtr res, ← restore]
  have words (p) : base.readU64 p = (serializeTx (calleeViewChain mem inv) (calleeViewMetas mem inv)
      (calleeViewSigners mem inv) (calleeViewIx mem inv) pid).readU64 p := rfl
  simp only [frameWord, words]
  cases pay
  case' collateral =>
    obtain ⟨b, -, pos, -, -, -, -, ⟨post, -⟩, -⟩ := handleWithdrawCollateral_complete bounds pol ne funds cs handler
  case' insurance => obtain ⟨b, -, -, -, -, pos, -, -, -, -, post⟩ := spec.insurance handler
  case' buffer => obtain ⟨b, -, -, -, -, pos, -, -, -, -, post⟩ := spec.buffer handler
  all_goals
    have tok : b.key 6 = splTokenProgId := token (Nat.lt_of_lt_of_le (by decide : 6 < 7) b.hLen)
    have transfer := post.spl tok
    obtain ⟨dst, committed, owned, len, -⟩ := transfer.dstCommit
    exact ⟨pos, transfer.credit,
      CpiHeader.of_commit res nd b 3 hi wr ⟨dst, committed, owned, len.trans transfer.dstSize.symm⟩⟩

open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSlotEffect

/-- Read the committed headers for a linked insurance or buffer debit. The market belongs
to Core. The SPL destination is written back under the committed CPI mode. -/
theorem debit_headers {op : LiveOp} {off : UInt64} {ch : Kit.CashChange} (which : CashOp op off ch)
    (pay : Payout op)
    {call : CpiCallArgs} {s t : SvmState} (step : SignedCpiCallSpec call s t)
    (handler : s.cpiHandler = linkedCore reg d fb stack linked)
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid s.mem (call.inv s))
    (ne : pid ≠ splToken2022ProgId) (funds : CalleeFunds s.mem (call.inv s))
    (policy : CpiPolicyAgave pid (fun m i => (nested reg d fb stack linked pid (call.inv s) m i).1))
    (tag : s.mem (call.inv s).dataPtr = op.code)
    {resolved views} (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (nd : (resolved.map (cpiInfoKey s.mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    (hi : 1 < resolved.length) (passed : resolved[1] ∈ (call.inv s).infos)
    (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[1] = true)
    (own : memEq32 s.mem resolved[1].ownerPtr (call.inv s).progKeyPtr = true) :
    let live := fun j (hj : j < resolved.length) =>
      CpiHeader.Live t (views[j]'(geom.lenEq ▸ hj)) (memReadPubkey s.mem resolved[j].ownerPtr)
        resolved[j].dataLen.toNat
    live 1 hi ∧ (∀ hd : 3 < resolved.length, resolved[3] ∈ (call.inv s).infos →
      cpiMetaAllowsWrite s.mem (call.inv s) resolved[3] = true → cpiModeOf s (call.inv s) = .committed →
      (∀ j : 6 < (calleeViewMetas s.mem (call.inv s)).length,
        ((calleeViewMetas s.mem (call.inv s))[6]'j).key = splTokenProgId) → live 3 hd) := by
  have ok := step.success
  rw [handler] at ok
  obtain ⟨-, cs, ct, actual, run⟩ := linked_core_cpi_run hReg hProg ok
  have eq := code_inj (run.opcode.2.trans tag)
  subst actual
  obtain ⟨bounds, pol, restore⟩ := run.view policy
  have spec := marketTransfers (post := ct) bounds pol ne funds cs
  have handled := run.handler
  rw [← restore] at handled
  cases which
  case fund | add => cases pay
  case' draw => obtain ⟨b, -, -, -, -, -, -, -, -, -, post⟩ := spec.insurance handled
  case' take => obtain ⟨b, -, -, -, -, -, -, -, -, -, post⟩ := spec.buffer handled
  all_goals
    obtain ⟨account, found, owner, size, -⟩ := post.stateCommit
    refine ⟨CpiHeader.writeback step run.writeback res nd geom hi passed wr (.inl own)
      (CpiHeader.of_commit res nd b 1 hi wr ⟨account, found, owner, size⟩), ?_⟩
    intro hd present writable mode token
    have tok : b.key 6 = splTokenProgId := token (Nat.lt_of_lt_of_le (by decide : 6 < 7) b.hLen)
    have transfer := post.spl tok
    obtain ⟨dst, committed, owned, len, -⟩ := transfer.dstCommit
    exact CpiHeader.writeback step run.writeback res nd geom hd present writable (.inr mode)
      (CpiHeader.of_commit res nd b 3 hd writable ⟨dst, committed, owned, len.trans transfer.dstSize.symm⟩)

/-- Each successful linked withdrawal credits the caller's destination by the full amount. -/
theorem linked_core_credit {op : LiveOp} (pay : Payout op)
    {call : CpiCallArgs} {s t : SvmState} (step : CpiStep call 0 s t)
    (handler : s.cpiHandler = linkedCore reg d fb stack linked)
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid s.mem (call.inv s))
    (ne : pid ≠ splToken2022ProgId) (funds : CalleeFunds s.mem (call.inv s))
    (policy : CpiPolicyAgave pid (fun m i => (nested reg d fb stack linked pid (call.inv s) m i).1))
    (len : (call.inv s).dataLen = 9) (fit : (call.inv s).dataPtr.toNat + 9 ≤ 2 ^ 64)
    (tag : s.mem (call.inv s).dataPtr = op.code)
    {resolved views} (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (nd : (resolved.map (cpiInfoKey s.mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    (hi : 3 < resolved.length) (passed : resolved[3] ∈ (call.inv s).infos)
    (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[3] = true)
    (mode : cpiModeOf s (call.inv s) = .committed) (size : 72 ≤ resolved[3].dataLen.toNat)
    (token : ∀ j : 6 < (calleeViewMetas s.mem (call.inv s)).length,
      ((calleeViewMetas s.mem (call.inv s))[6]'j).key = splTokenProgId) :
    let amt := s.readU64 ((call.inv s).dataPtr + 1)
    let p := resolved[3].dataPtr + 64
    0 < amt ∧ (s.readU64 p).toNat + amt.toNat = (t.readU64 p).toNat ∧
      CpiHeader.Live t (views[3]'(geom.lenEq ▸ hi)) (memReadPubkey s.mem resolved[3].ownerPtr)
        resolved[3].dataLen.toNat := by
  have callOk := signedCall_of_run step
  have write := committedWord callOk mode res geom hi passed wr 64 size (by decide)
  have ok := callOk.success
  rw [handler] at ok
  obtain ⟨cs, ct, o, run, words⟩ := linked_core_slot_words hReg hProg ok res nd geom hi wr
  have credit := payout_credit run ((code_inj (run.opcode.2.trans tag)).symm ▸ pay) funds policy ne res nd hi wr token
  have amt : byteArrayReadU64 (calleeViewIx s.mem (call.inv s)) 1 = s.readU64 ((call.inv s).dataPtr + 1) :=
    byteArrayReadU64_readByteArray s (call.inv s).dataPtr (call.inv s).dataLen.toNat 1 (len ▸ by decide) fit
  obtain ⟨pre, post⟩ := words 64 size
  dsimp only at credit ⊢
  rw [amt, pre, ← post, ← write] at credit
  exact ⟨credit.1, credit.2.1,
    CpiHeader.writeback callOk run.writeback res nd geom hi passed wr (.inr mode) credit.2.2⟩

/-- Every successful linked market transfer reaches the caller's actual post-CPI state. -/
theorem linked_core_cash_writeback {op : LiveOp} {off : UInt64} {ch : Kit.CashChange}
    (which : CashOp op off ch) {call : CpiCallArgs} {s t : SvmState} (step : CpiStep call 0 s t)
    (handler : s.cpiHandler = linkedCore reg d fb stack linked)
    (hReg : reg pid = some Core.dispatch) (hProg : isProgInv pid s.mem (call.inv s))
    (ne : pid ≠ splToken2022ProgId) (funds : CalleeFunds s.mem (call.inv s))
    (policy : CpiPolicyAgave pid (fun m i => (nested reg d fb stack linked pid (call.inv s) m i).1))
    (len : (call.inv s).dataLen = 9) (fit : (call.inv s).dataPtr.toNat + 9 ≤ 2 ^ 64)
    (tag : s.mem (call.inv s).dataPtr = op.code)
    {resolved views} (res : resolveCpiInfos s.mem (call.inv s) = some resolved)
    (nd : (resolved.map (cpiInfoKey s.mem)).Nodup) (geom : CpiCommitAuto.CpiSlotsGeom resolved views)
    (hi : 1 < resolved.length) (passed : resolved[1] ∈ (call.inv s).infos)
    (wr : cpiMetaAllowsWrite s.mem (call.inv s) resolved[1] = true)
    (own : memEq32 s.mem resolved[1].ownerPtr (call.inv s).progKeyPtr = true)
    (size : MktOff.size.toNat ≤ resolved[1].dataLen.toNat) :
    CashEffect ch off resolved[1].dataPtr (s.readU64 ((call.inv s).dataPtr + 1)) s.mem t.mem := by
  have run := signedCall_of_run step
  have slot := ownedSlot run res geom hi passed wr own
  have ok := run.success
  rw [handler] at ok
  have valid : off.toNat + 8 ≤ MktOff.size.toNat := by
    cases which
    all_goals decide
  have effect := linked_core_cash which hReg hProg ok ne funds policy len fit tag res nd geom hi wr size
  refine ⟨effect.1, effect.2.1, ?_, ?_, ?_⟩
  · exact (slot.word off (Nat.le_trans valid size)).trans effect.2.2.1
  · exact (slot.word MktOff.insFronted (Nat.le_trans (by decide) size)).trans effect.2.2.2.1
  · exact (slot.byte MktOff.status (Nat.lt_of_lt_of_le (by decide) size)).trans effect.2.2.2.2

open LeanSVM.Verify.TxCommitFrame

/-- A committed transfer changes the selected balance by exactly the instruction amount. -/
def MarketEffect (ch : Kit.CashChange) (off amt : UInt64) (a b : Market) : Prop :=
  let cash (m : Market) := if off = MktOff.insurance then m.insurance else m.buffer
  0 < amt ∧ ch.allowed (cash a) amt ∧ cash b = ch.update (cash a) amt ∧
    b.insFronted = a.insFronted ∧ b.status = a.status

/-- Lift the signed call's effect to the account database under the caller's market frame. -/
theorem CashEffect.commit {op off ch amt} {c ms sg ix pid n} {b : TxSlotBundle c ms sg ix pid n}
    {i : Fin n} {s t post : SvmState} (change : CashEffect ch off (b.dataPtr i.val) amt s.mem t.mem)
    (which : CashOp op off ch) (wr : WritableSlot b i)
    (live : post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (owner : accOwner post (b.slotPtr i.val) = (b.acct i).owner)
    (len : (post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size)
    (fit : Market.size.toNat ≤ (b.acct i).data.size)
    (before : AccMemUnchanged b.sPre s (b.dataPtr i.val) Market.size)
    (after : AccMemUnchanged t post (b.dataPtr i.val) Market.size) :
    ∃ a, (commitTx c ms sg post).accts (b.key i) = some a ∧ a.lamports ≠ 0 ∧
      MarketEffect ch off amt (Market.readBytes (b.acct i).data) (Market.readBytes a.data) := by
  apply commitEffect (svm_codec Market) (MarketEffect ch off amt) wr live owner len fit before after
  cases which
  all_goals exact change

end Percolator.Verify.PromiseLinkedCoreCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseLinkedCoreCpi."
