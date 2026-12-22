import Percolator.Verify.TypedChainComposition
import Percolator.Verify.TypedVaultWithdrawFull
import Percolator.Verify.TypedInsWithdrawPayment
import Percolator.Verify.TypedRewardClaimTail
import Percolator.Verify.TypedOracleAdapterSpecs
import Percolator.Verify.TypedOracleAmmSpecs
import Percolator.Verify.TypedOutageExit
import Percolator.Verify.TypedCoreUnconditionalExit

/-!
Dispatcher semantics for the six production binaries. Routing is checked against the actual
program definitions. Protocol lifts retain the hypotheses and final-state facts of their handler
proofs. Binary names and entry functions provide the attachment point for future ELF certificates.
-/
set_option autoImplicit false

namespace Percolator.Verify.TypedEntrypointDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto Percolator
open LeanSVM.AccountView OracleAdapter TypedAccounts

/-- Stable keys for the six production artifacts. -/
inductive BinaryEntrypoint where
  | percolator | oracle_adapter | reward_module | insurance_module | oracle_amm_matcher | percolator_vault
  deriving DecidableEq, Repr

/-- The ABI boundary to which a byte-specific refinement certificate can be attached. -/
structure EntrypointSpec where
  name : String
  entry : Ptr → SvmState → UInt64 × SvmState
  dispatch : Ptr → SolanaM Unit
  runs : ∀ input s, entry input s = SolanaM.runEntry (dispatch input) s

def BinaryEntrypoint.spec : BinaryEntrypoint → EntrypointSpec
  | .percolator => ⟨"percolator", Core.entrypoint, Core.dispatch, fun _ _ => rfl⟩
  | .oracle_adapter => ⟨"oracle_adapter", OracleAdapter.entrypoint, OracleAdapter.dispatch, fun _ _ => rfl⟩
  | .reward_module => ⟨"reward_module", RewardModule.entrypoint, RewardModule.dispatch, fun _ _ => rfl⟩
  | .insurance_module => ⟨"insurance_module", InsuranceModule.entrypoint, InsuranceModule.dispatch, fun _ _ => rfl⟩
  | .oracle_amm_matcher => ⟨"oracle_amm_matcher", OracleAmmMatcher.entrypoint,
      OracleAmmMatcher.dispatch, fun _ _ => rfl⟩
  | .percolator_vault => ⟨"percolator_vault", PercolatorVault.entrypoint, PercolatorVault.dispatch, fun _ _ => rfl⟩

/-- Exact opcode-to-handler tables, including Core's retired-opcode gaps. -/
def BinaryEntrypoint.routes : BinaryEntrypoint → List (UInt8 × (Ptr → SolanaM Unit))
  | .percolator => TypedFrozenAndGenesis.liveOps.map fun op => (op.code, op.handler)
  | .oracle_adapter => [
      (0, OracleAdapter.handleInitAdapter),
      (1, OracleAdapter.handleCrank)]
  | .reward_module => [
      (0, RewardModule.handleInitReward),
      (1, RewardModule.handleStartEpoch),
      (2, RewardModule.handleSubmitBid),
      (3, RewardModule.handleSettleEpoch),
      (4, RewardModule.handleClaimQuote)]
  | .insurance_module => [
      (0, InsuranceModule.handleInitPool),
      (1, InsuranceModule.handleDeposit),
      (2, InsuranceModule.handleWithdraw),
      (3, InsuranceModule.handleCloseReceipt),
      (4, InsuranceModule.handleRequestWithdraw),
      (5, InsuranceModule.handleCancelWithdraw)]
  | .oracle_amm_matcher => [
      (0, OracleAmmMatcher.handleInitOracleAmm),
      (2, OracleAmmMatcher.handleOracleAmmQuote),
      (3, OracleAmmMatcher.handleRequestAmmExit),
      (4, OracleAmmMatcher.handleCancelAmmExit)]
  | .percolator_vault => [
      (0, PercolatorVault.handleInitVault),
      (1, PercolatorVault.handleSetVaultMatcher),
      (2, PercolatorVault.handleDepositVault),
      (3, PercolatorVault.handleWithdrawVault),
      (4, PercolatorVault.handleVaultTakeoverLiquidate),
      (5, PercolatorVault.handleRequestWithdrawVault),
      (6, PercolatorVault.handleCancelWithdrawVault),
      (7, PercolatorVault.handleRequestVaultAmmExit),
      (8, PercolatorVault.handleCancelVaultAmmExit),
      (9, PercolatorVault.handleSettleMaturedWithdrawVault)]

def route : List (UInt8 × (Ptr → SolanaM Unit)) → UInt8 → Ptr → SolanaM Unit
  | [], _, _ => SolanaM.fail PErr.invalidInstruction
  | (code, handler) :: rest, op, input =>
    if op == code then handler input else route rest op input

def lookup : List (UInt8 × (Ptr → SolanaM Unit)) → UInt8 → Option (Ptr → SolanaM Unit)
  | [], _ => none
  | (code, handler) :: rest, op => if op == code then some handler else lookup rest op

private theorem route_lookup (rs) (op) (input) :
    route rs op input = (lookup rs op).getD (fun _ => SolanaM.fail PErr.invalidInstruction) input := by
  induction rs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨code, handler⟩
    simp only [route, lookup]
    split
    · rfl
    · exact ih

/-- Exact full-dispatch equation for every binary, including parse and length failures. -/
theorem dispatch_shape (b : BinaryEntrypoint) (input : Ptr) :
    b.spec.dispatch input = (do
      let (_, _, ix, _) ← parseIxOnly input
      SolanaM.require (ix.len ≥ 1) Err.invalidInstructionData
      let op ← loadU8 ix.ptr 0
      route b.routes op input) := by
  cases b
  all_goals rfl

/-- The entry ABI preserves success and normalizes even a raw zero error to a nonzero error. -/
theorem entry_result (b : BinaryEntrypoint) (input : Ptr) (s : SvmState) :
    b.spec.entry input s = match b.spec.dispatch input s with
      | .ok () t => (0, t)
      | .err code t => (if code == 0 then Err.customBase else code, t) := b.spec.runs input s

theorem entry_ok_iff (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} :
    b.spec.entry input s = (0, t) ↔ b.spec.dispatch input s = .ok () t := by
  rw [entry_result]
  cases h : b.spec.dispatch input s with
  | ok u post =>
    cases u
    simp
  | err code post =>
    by_cases hz : code = 0
    · simp [hz, Err.customBase]
    · simp [hz]

theorem entry_error_iff (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} {code : UInt64}
    (nonzero : code ≠ 0) :
    b.spec.entry input s = (code, t) ↔ ∃ raw,
      b.spec.dispatch input s = .err raw t ∧ code = (if raw == 0 then Err.customBase else raw) := by
  rw [entry_result]
  cases h : b.spec.dispatch input s with
  | ok u post =>
    cases u
    simp [Ne.symm nonzero]
  | err raw post =>
    constructor
    · intro eq
      cases eq
      exact ⟨raw, rfl, rfl⟩
    · rintro ⟨r, hr, hc⟩
      cases hr
      rw [hc]

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

/-- A failed parse propagates its state and normalized, nonzero ABI error. -/
theorem entry_parse_error (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState} {code : UInt64}
    (parsed : parseIxOnly input s = .err code t) :
    b.spec.entry input s = (if code == 0 then Err.customBase else code, t) ∧
      (if code == 0 then Err.customBase else code) ≠ 0 := by
  rw [entry_result, dispatch_shape]
  simp only [Bind.bind, SolanaM.bind, parsed]
  refine ⟨True.intro, ?_⟩
  by_cases zero : code = 0
  · simp [zero, Err.customBase]
  · simp [zero]

section Parsed
variable (b : BinaryEntrypoint) {input : Ptr} {s : SvmState} {n : UInt64}
  {acc : AccountView} {ix : LeanSVM.ByteSlice} {pid : Ptr}
  (parsed : parseIxOnly input s = .ok (n, acc, ix, pid) s) (len : 1 ≤ ix.len.toNat)

include parsed len

private theorem dispatch_route : b.spec.dispatch input s = route b.routes (s.readU8 ix.ptr) input s := by
  rw [dispatch_shape]
  simp only [bind_ok parsed, bind_ok (require_succeeds _ _ s
    (decide_eq_true (UInt64.le_iff_toNat_le.mpr len) : decide (ix.len ≥ 1) = true))]
  exact bind_ok (congrArg (SvmStep.ok · s) (congrArg s.readU8 (u64_add_0 _)))

/-- On any assigned opcode, entry success is equivalent to that exact handler's success. -/
theorem entry_handler_iff {handler : Ptr → SolanaM Unit}
    (assigned : lookup b.routes (s.readU8 ix.ptr) = some handler) {t : SvmState} :
    b.spec.entry input s = (0, t) ↔ handler input s = .ok () t := by
  rw [entry_ok_iff, dispatch_route b parsed len, route_lookup, assigned]
  rfl

/-- Assigned opcodes preserve the entire handler return, including normalized errors. -/
theorem entry_handler_result {handler : Ptr → SolanaM Unit}
    (assigned : lookup b.routes (s.readU8 ix.ptr) = some handler) :
    b.spec.entry input s = SolanaM.runEntry (handler input) s := by
  rw [b.spec.runs]
  unfold SolanaM.runEntry
  rw [dispatch_route b parsed len, route_lookup, assigned]
  rfl

/-- Unknown and retired opcodes fail without changing state and cannot return success. -/
theorem entry_unknown (unknown : lookup b.routes (s.readU8 ix.ptr) = none) :
    b.spec.entry input s = (PErr.invalidInstruction, s) ∧ PErr.invalidInstruction ≠ 0 := by
  rw [entry_result, dispatch_route b parsed len, route_lookup, unknown]
  exact ⟨rfl, by decide⟩

omit len in
/-- Empty instruction data fails before reading an opcode. -/
theorem entry_empty (empty : ¬ 1 ≤ ix.len.toNat) :
    b.spec.entry input s = (Err.invalidInstructionData, s) ∧ Err.invalidInstructionData ≠ 0 := by
  rw [entry_result, dispatch_shape]
  simp only [bind_ok parsed, SolanaM.require,
    (decide_eq_false fun h => empty (UInt64.le_iff_toNat_le.mp h) : decide (ix.len ≥ 1) = false)]
  exact ⟨rfl, by decide⟩
end Parsed

/-- A parsed nonempty instruction carrying a specific opcode. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op

/-- A compact routing rule usable by concrete protocol proofs. -/
theorem entry_opcode_iff (b : BinaryEntrypoint) {op : UInt8} {handler : Ptr → SolanaM Unit}
    {input : Ptr} {s t : SvmState} (opcode : OpcodeInput op input s)
    (assigned : lookup b.routes op = some handler) :
    b.spec.entry input s = (0, t) ↔ handler input s = .ok () t := by
  obtain ⟨n, acc, ix, pid, parsed, len, byte⟩ := opcode
  exact entry_handler_iff b parsed len (byte ▸ assigned)

/-- Every successful entry identifies a parsed live opcode and its exact successful handler. -/
theorem entry_success_cases (b : BinaryEntrypoint) {input : Ptr} {s t : SvmState}
    (success : b.spec.entry input s = (0, t)) :
    ∃ (op : UInt8) (handler : Ptr → SolanaM Unit), OpcodeInput op input s ∧
      lookup b.routes op = some handler ∧ handler input s = .ok () t := by
  have run := (entry_ok_iff b).mp success
  rw [dispatch_shape] at run
  obtain ⟨⟨n, acc, ix, pid⟩, u, parsed, rest⟩ := (bind_ok_iff ..).mp run
  cases PureM.parseIxOnly input s _ u parsed
  obtain ⟨_, _, req, _⟩ := (bind_ok_iff ..).mp rest
  have len := UInt64.le_iff_toNat_le.mp (of_decide_eq_true ((require_ok_iff ..).mp req).1)
  have routed := dispatch_route b parsed len |>.symm.trans ((entry_ok_iff b).mp success)
  rw [route_lookup] at routed
  cases found : lookup b.routes (s.readU8 ix.ptr) with
  | none => simp [found, SolanaM.fail] at routed
  | some handler =>
    exact ⟨s.readU8 ix.ptr, handler, ⟨n, acc, ix, pid, parsed, len, rfl⟩,
      found, by simpa only [found, Option.getD_some] using routed⟩

open OracleAdapter in
theorem oracle_adapter_crank_sound (input : Ptr) (s s' : SvmState)
    (opcode : OpcodeInput 1 input s)
    (h : OracleAdapter.entrypoint input s = (0, s')) :
    ∃ n adp ix progId mkt feed orac perc aData curSlot curTs s1 feedType flags,
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok mkt s ∧ nextCursor mkt s =
    .ok feed s ∧ nextCursor feed s = .ok orac s ∧ nextCursor orac s = .ok perc s ∧ aData = dataPtr adp ∧
    readPubkey s (keyPtr perc) = readPubkey s (aData + AdpOff.percProg) ∧ readPubkey s (keyPtr mkt) =
    readPubkey s (aData + AdpOff.market) ∧ getClockSlotAndTs s = .ok (curSlot, curTs) s1 ∧ feedType =
    s1.readU8 (aData + AdpOff.feedType) ∧ flags = s1.readU8 (aData + AdpOff.flags) ∧ (feedType = FEED_PYTH_V2 →
    (flags &&& FLAG_PIN_FID) ≠ 0 → readPubkey s1 (dataPtr feed + PythOff.feedId) =
    readPubkey s1 (aData + AdpOff.feedId)) := by
  have run := (entry_opcode_iff .oracle_adapter opcode (by rfl)).mp h
  exact TypedOracleAdapterSpecs.oracleAdapter_crank_respects_pin_and_auth input s s' run

open OracleAdapter in
theorem oracle_adapter_init_sound (input : Ptr) (s s' : SvmState)
    (opcode : OpcodeInput 0 input s)
    (h : OracleAdapter.entrypoint input s = (0, s')) :
    ∃ (n : UInt64) (adp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (admin perc mkt : AccountView) (aData : Ptr) (feedType : UInt8),
    Input.parseIxOnly input s = .ok (n, adp, ix, progId) s ∧ nextCursor adp s = .ok admin s ∧ nextCursor admin s =
    .ok perc s ∧ nextCursor perc s = .ok mkt s ∧ aData = dataPtr adp ∧ feedType = s.readU8 (ix.ptr + 2) ∧
    (SpanValid aData AdpOff.hybridSize → spansDisjoint aData AdpOff.hybridSize (keyPtr perc) 32 →
    spansDisjoint aData AdpOff.hybridSize (keyPtr mkt) 32 → spansDisjoint aData AdpOff.hybridSize (ix.ptr + 28) 32 →
    (keyPtr perc).toNat + 32 ≤ 2 ^ 64 → (keyPtr mkt).toNat + 32 ≤ 2 ^ 64 → (ix.ptr + 28).toNat + 32 ≤ 2 ^ 64 →
    s'.readU32 (aData + AdpOff.magic) = MAGIC_ADAPTER ∧ s'.readU8 (aData + AdpOff.feedType) = feedType ∧
    readPubkey s' (aData + AdpOff.percProg) = readPubkey s (keyPtr perc) ∧ readPubkey s' (aData + AdpOff.market) =
    readPubkey s (keyPtr mkt) ∧ ((s'.readU8 (aData + AdpOff.flags) &&& FLAG_PIN_FID) ≠ 0 →
    readPubkey s' (aData + AdpOff.feedId) = readPubkey s (ix.ptr + 28))) := by
  have run := (entry_opcode_iff .oracle_adapter opcode (by rfl)).mp h
  exact TypedOracleAdapterSpecs.oracleAdapter_init_pins_feed_and_market input s s' run

open OracleAmmMatcher LeanSVM.AccountView in
theorem oracle_amm_quote_sound {input : Ptr} {s s' : SvmState} (opcode : OpcodeInput 2 input s)
    (h : OracleAmmMatcher.entrypoint input s = (0, s')) :
    ∃ (ctx feedAcc lpPfl : AccountView) (ix : LeanSVM.ByteSlice) (progId d : Ptr) (reqSeq maxQty :
    UInt64), Input.parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feedAcc, lpPfl, ix, progId) s ∧ d = dataPtr
    ctx ∧ reqSeq = s.readU64 (ix.ptr + 24) ∧ maxQty = s.readU64 (ix.ptr + 32 + 16) ∧ s.readU32 (d + AmmOff.magic)
    = MAGIC_MRET ∧ readPubkey s (keyPtr lpPfl) = readPubkey s (d + AmmOff.lpPfl) ∧ (SpanValid d AmmOff.size →
    s'.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ s'.readU32 (d + AmmOff.status) = 0 ∧ s'.readU64 (d + AmmOff.seq) =
    reqSeq ∧ s'.readU64 (d + AmmOff.quotesBase + 8) ≤ maxQty ∧ ∃ (s0 s1 : SvmState) (mSlot nAllowed : UInt64)
    (ft : UInt8) (pin : Bool) (maxAge curSlot curTs price conf : UInt64), nAllowed = (s.readU8 (d +
    AmmOff.allowedCount)).toUInt64 ∧ 1 ≤ nAllowed.toNat ∧ nAllowed ≤ MAX_LEGS ∧ mSlot < nAllowed ∧
    parseOracleFeed feedAcc (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) (d +
    AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedOwner) (d + AmmOff.slotsBase + mSlot *
    AmmOff.slotStride + AmmSlotOff.feedId) ft pin false maxAge curSlot curTs s0 = .ok (price, conf) s1 ∧ readPubkey s0
    (keyPtr feedAcc) = readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride + AmmSlotOff.feedAccount) ∧
    readPubkey s0 (ownerPtr feedAcc) = readPubkey s0 (d + AmmOff.slotsBase + mSlot * AmmOff.slotStride +
    AmmSlotOff.feedOwner)) := by
  have run := (entry_opcode_iff .oracle_amm_matcher opcode (by rfl)).mp h
  exact TypedOracleAmmSpecs.oracleAmm_match_bounds_and_return_header run

open PercolatorVault TypedVaultWithdrawFull TypedVaultWithdrawFinal TypedVaultWithdrawExists
  TypedVaultWithdrawCpi TypedReduceOnlyForward TypedReduceOnlyForwardStep LeanSVM.Verify.MathSpecs in
theorem vault_request_delayed_exists (input : Ptr) (r : ReqAccs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (_hDelay : s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdr : ReqHdr (11 - 6 + UInt64.ofNat mkts.length) input r ix progId s)
    (room : StackRoom s 400) (align : s.stackSp.toNat % 8 = 0)
    (lay : ReqLay r ix mkts) (rh : ReqHyp r ix s)
    (fh : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mkts s.slot 2 s)
    (opcode : OpcodeInput 5 input s) :
    ∃ s1, PercolatorVault.entrypoint input s = (0, s1) ∧ ReqPost r ix s s1 := by
  obtain ⟨t, run, post⟩ := TypedVaultWithdrawFull.handleRequestWithdrawVault_delayed_exists
    input r mkts ix progId s _hDelay hdr room align lay rh fh
  exact ⟨t, (entry_opcode_iff .percolator_vault opcode (by rfl)).mpr run, post⟩

open PercolatorVault TypedVaultWithdrawFull TypedVaultWithdrawFinal TypedVaultWithdrawExists
  TypedVaultWithdrawCpi TypedReduceOnlyForward TypedReduceOnlyForwardStep LeanSVM.Verify.MathSpecs in
theorem vault_withdraw_delayed_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s)
    (opcode : OpcodeInput 3 input s) :
    ∃ v, PercolatorVault.entrypoint input s = (0, v) ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
      payoutOfFull a ix s =
        (let live := payoutOf a ix s
         let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
           (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
         if live ≤ capLim then live else capLim) ∧
      (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        payoutOfFull a ix s =
          (let live := payoutOf a ix s
           let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
           if live ≤ exitCap then live else exitCap) ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨t, run, post⟩ := TypedVaultWithdrawFull.handleWithdrawVault_delayed_exists
    input a mkts ix progId s hDelay hPendPos hBurnLe hMatured safe hdr room align layT nh fh h BH PH C
  exact ⟨t, (entry_opcode_iff .percolator_vault opcode (by rfl)).mpr run, post⟩

open TypedRewardClaimTail TypedRewardClaimExists RewardModule LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTransport in
theorem reward_claim_payment_exists {s : SvmState} {accs : List SerializedAccSpec} {ixLen : UInt64}
    {cfg ep rc bd au qv dt qm tp : AccountView}
    (valid : ValidSerializedInput s ACC_MEM_LO accs ixLen) (len : 9 ≤ accs.length)
    (h0 : cfg = accPtr ACC_MEM_LO accs 0) (h1 : ep = accPtr ACC_MEM_LO accs 1)
    (h2 : rc = accPtr ACC_MEM_LO accs 2) (h3 : bd = accPtr ACC_MEM_LO accs 3)
    (h4 : au = accPtr ACC_MEM_LO accs 4) (h5 : qv = accPtr ACC_MEM_LO accs 5)
    (h6 : dt = accPtr ACC_MEM_LO accs 6) (h7 : qm = accPtr ACC_MEM_LO accs 7)
    (h8 : tp = accPtr ACC_MEM_LO accs 8)
    (G : ClaimGuards s (UInt64.ofNat accs.length) cfg ep rc bd au qv dt qm tp
      (afterAccsPtr ACC_MEM_LO accs + 8 + ixLen))
    (room : StackRoom s 457)
    (lam : (s.readU64 (bd + ABI.accLamportsOffset)).toNat + (s.readU64 (rc + ABI.accLamportsOffset)).toNat <
      2 ^ 64)
    (sw0 : ¬ (0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat ∧
        0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) 0)
    (fit : 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
        2 ^ 64 ∧ floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
          (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat <
          2 ^ 64)
    (swPos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      SweepIn s cfg ep (s.readU64 (ep.dataPtr + EpochOff.totalBids))
        (s.readU64 (rc.dataPtr + BidOff.amount)) r)
    (pos : ∀ r : UInt64, 0 < (s.readU64 (rc.dataPtr + BidOff.amount)).toNat →
      0 < (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat →
      r.toNat = floorMulDiv (s.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (s.readU64 (rc.dataPtr + BidOff.amount)).toNat
        (s.readU64 (ep.dataPtr + EpochOff.totalBids) + s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat →
      0 < r.toNat → PosIn s cfg ep au qv dt qm tp r)
    (opcode : OpcodeInput 4 ACC_MEM_LO s) :
    ∃ u, RewardModule.entrypoint ACC_MEM_LO s = (0, u) ∧ ClaimPost cfg ep rc bd qv dt s u := by
  obtain ⟨u, run, post⟩ := TypedRewardClaimTail.handleClaimQuote_exists
    valid len h0 h1 h2 h3 h4 h5 h6 h7 h8 G room lam sw0 fit swPos pos
  exact ⟨u, (entry_opcode_iff .reward_module opcode (by rfl)).mpr run, post⟩

/-- Final-state insurance/buffer payment, including burned shares and exact SPL balance changes. -/
def InsurancePayment (kind : UInt8) (s : SvmState) (input : Ptr)
    (pool receipt mkt destTok vault : AccountView) (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop :=
  ∃ t, InsuranceModule.entrypoint input s = (0, t) ∧
    t.readU64 (pool.dataPtr + InsuranceModule.InsPoolOff.totalShares) =
      s.readU64 (pool.dataPtr + InsuranceModule.InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    t.readU64 (receipt.dataPtr + InsuranceModule.InsRecOff.shares) =
      s.readU64 (receipt.dataPtr + InsuranceModule.InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    (0 < TypedInsWithdrawExists.wdPayNat s ix pool.dataPtr receipt.dataPtr ins → ∃ payout : UInt64,
      payout.toNat = TypedInsWithdrawExists.wdPayNat s ix pool.dataPtr receipt.dataPtr ins ∧
      splBalance t destTok = splBalance s destTok + payout ∧
      splBalance t vault = splBalance s vault - payout ∧
      t.readU64 (mkt.dataPtr + InsuranceModule.poolCashOff kind) =
        s.readU64 (mkt.dataPtr + InsuranceModule.poolCashOff kind) - payout)

section Insurance
open TypedInsWithdrawExists TypedInsWithdrawPayment InsuranceModule
variable {s : SvmState} {input : Ptr} {n : UInt64}
  {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
  {ix : LeanSVM.ByteSlice} {ins : UInt64}
private theorem peek_kind {kind : UInt8}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (byte : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = kind) :
    peekPoolKind input s = .ok kind s := by
  have n10 := of_decide_eq_true (Bool.and_eq_true_iff.mp H.parsed.ok).1
  have hn : n ≥ 1 := UInt64.le_trans (by decide : (1 : UInt64) ≤ 10) n10
  have hl : s.readU64 (pool + ABI.accDataLenOffset) > InsPoolOff.poolKind :=
    UInt64.lt_of_lt_of_le (by decide : InsPoolOff.poolKind < InsPoolOff.size) H.guards.poolLen
  unfold peekPoolKind
  rw [bind_ok H.parsed.parse]
  dsimp only
  rw [bind_ok (show AccountView.dataLen pool s =
    .ok (s.readU64 (pool + ABI.accDataLenOffset)) s from rfl)]
  simp only [hn, hl, decide_true, Bool.true_and, ↓reduceIte]
  exact congrArg (SvmStep.ok · s) byte

theorem insurance_withdraw_insurance_payment_exists
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 0 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (opcode : OpcodeInput 2 input s)
    (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 0)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    InsurancePayment 0 s input pool receipt mkt destTok vault ix ins := by
  obtain ⟨t, run, post⟩ := handleWithdrawInsurance_payment_exists H X link
  refine ⟨t, (entry_opcode_iff .insurance_module opcode (by rfl)).mpr ?_, post⟩
  exact (bind_ok (peek_kind H kind)).trans run

theorem insurance_withdraw_buffer_payment_exists
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins)
    (X : ∀ tE, WdKept (Wfoot receipt.dataPtr pool.dataPtr) 96 s tE →
      0 < wdPayNat s ix pool.dataPtr receipt.dataPtr ins →
      PayExtra 1 tE percProg dex mkt pool destTok mint vault tokProg receipt.dataPtr pool.dataPtr
        (wdPayNat s ix pool.dataPtr receipt.dataPtr ins))
    (opcode : OpcodeInput 2 input s)
    (kind : s.readU8 (pool.dataPtr + InsPoolOff.poolKind) = 1)
    (link : s.linkedCalleeProgs.contains (pubkeyToBytes (accKey s percProg)) = true) :
    InsurancePayment 1 s input pool receipt mkt destTok vault ix ins := by
  obtain ⟨t, run, post⟩ := handleWithdrawBuffer_payment_exists H X link
  refine ⟨t, (entry_opcode_iff .insurance_module opcode (by rfl)).mpr ?_, post⟩
  exact (bind_ok (peek_kind H kind)).trans run

end Insurance

open TypedChainComposition in
/-- Full Core entry success preserves the protocol invariant, frozen authorization keys, and
vault backing inequality by composing the concrete handler preservation theorems. -/
theorem core_entrypoint_protocol (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c := by
  have run : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () t :=
    (entry_ok_iff .percolator).mp success
  obtain ⟨k, step⟩ := typed_of_exec w bounds policy h22 signed scope
  have committed : executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi =
      commitTx c metas signers t := by
    simp only [executeChainTxnWithCpi, run]
  rw [committed] at step
  have facts := step.facts (TypedComposition.waveHandlers w) inv
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩

open TypedChainComposition in
/-- Under the unified Agave + Token-2022 CPI policy, `Token2022NoOwnerEscalation` is discharged
automatically with no separate Token-2022 frame hypothesis. -/
theorem core_entrypoint_protocol_token2022Policy (w : TypedWorld) {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c :=
  core_entrypoint_protocol w bounds inv policy.toAgave
    (TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy) signed scope success

open TypedChainComposition in
/-- Under the classic SPL-Token `defaultCpiHandler`, both CPI policy and Token-2022 non-escalation
are discharged unconditionally, so classic SPL-Token market safety is unchanged. -/
theorem core_entrypoint_protocol_defaultCpi (w : TypedWorld) {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix defaultCpiHandler)
    (success : Core.entrypoint ACC_MEM_LO (serializeTx c metas signers ix w.progId) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c :=
  core_entrypoint_protocol w bounds inv
    (defaultCpiHandler_satisfies_cpiPolicyAgave w.progId)
    (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation w.progId)
    signed scope success

open TypedChainComposition TypedCoreNoninterference in
/-- Successful Core entry preserves another owner's flat, nondelegated portfolio and capital floor. -/
theorem core_entrypoint_noninterference {w : TypedWorld} {c metas signers ix cpi}
    {ownerKey pflKey : Pubkey} {minCap : Nat} {t : SvmState}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap := by
  have run : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () t :=
    (entry_ok_iff .percolator).mp success
  simpa only [executeChainTxnWithCpi, run] using
    TypedCoreUnconditionalExit.core_dispatch_preserves_flat_nondelegated flat absent bounds policy h22

open TypedChainComposition TypedCoreNoninterference in
/-- Under the unified Agave + Token-2022 CPI policy, another owner's flat nondelegated portfolio
is preserved with no separate Token-2022 frame hypothesis. -/
theorem core_entrypoint_noninterference_token2022Policy {w : TypedWorld} {c metas signers ix cpi}
    {ownerKey pflKey : Pubkey} {minCap : Nat} {t : SvmState}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap :=
  core_entrypoint_noninterference flat absent bounds policy.toAgave
    (TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy) success

open TypedChainComposition TypedCoreNoninterference in
/-- Under the classic SPL-Token `defaultCpiHandler`, flat-portfolio noninterference holds with no
extra CPI or Token-2022 hypotheses. -/
theorem core_entrypoint_noninterference_defaultCpi {w : TypedWorld} {c metas signers ix}
    {ownerKey pflKey : Pubkey} {minCap : Nat} {t : SvmState}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (success : Core.entrypoint ACC_MEM_LO (serializeTx c metas signers ix w.progId) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap :=
  core_entrypoint_noninterference flat absent bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave w.progId)
    (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation w.progId) success

open TypedChainComposition TypedCoreNoninterference in
/-- Classic SPL-Token collateral isolation: under `CpiPolicyAgaveToken2022`, any successful Core
entrypoint execution (including transactions passing Token-2022 accounts) preserves an SPL-Token
DEX's invariant, frozen authorities, vault backing inequality, and non-signing flat portfolios. -/
theorem core_entrypoint_spl_collateral_safety_unchanged (w : TypedWorld) {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {cpi : VerifyCpiHandler} {ownerKey pflKey : Pubkey} {minCap : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c ∧
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
        (commitTx c metas signers t) pflKey minCap := by
  have proto := core_entrypoint_protocol_token2022Policy w bounds inv policy signed scope success
  have ni := core_entrypoint_noninterference_token2022Policy flat absent bounds policy success
  exact ⟨proto.1, proto.2.1, proto.2.2, ni⟩

open TypedOutageExit TypedWindDownTrace TypedChainComposition LeanSVM.Verify.ChainLiveness in
theorem core_entrypoint_exit_exists (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup) (hd : c.accts dexKey = some d)
    (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat) (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (pflOf f).magic = MAGIC_PORTFOLIO)
    (linked : (pflOf f).dex = dexKey ∧ (pflOf f).owner = ownerKey) (tokId : tokKey = splTokenProgId)
    (dexMint : (dexOf d).quoteMint = mintKey) (dexVault : (dexOf d).vaultPda = vaultKey)
    (flat : ∀ j : UInt64, j.toNat < 8 → (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
      (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT)
    (capGe : amount.toNat ≤ (pflOf f).capital.toNat)
    (noOv : ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (pflOf f).totalIm.toNat ≤ ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat) (vaultBalGe : amount.toNat ≤ (dexOf d).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals) (vaultSt : byteArrayRead vlt.data 108 = 1)
    (destSt : byteArrayRead dst.data 108 = 1) (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
    (destNN : byteArrayReadU32 dst.data 109 = 0) (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump) (pubkeyToBytes pid) = pubkeyToBytes
    vaultKey) (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) : ∃ t,
      Core.entrypoint ACC_MEM_LO
    (serializeTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = (0, t)
    ∧ ∃ vlt' dst',
      (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t).accts
        vaultKey = some vlt' ∧
      (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t).accts
        destKey = some dst' ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨t, run, post⟩ := TypedOutageExit.op7_withdraw_constructive
    c pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey d f dst mnt vlt ix amount
    bounds distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt amtPos owner size magic linked tokId
    dexMint dexVault flat capGe noOv imOk totCapGe vaultBalGe splOwn splSz mintInit mintDec
    vaultSt destSt vaultMint destMint vaultNN destNN vaultAuth splBal splNoOv pda offCurve vaultDelegate
  obtain ⟨_, _, d', f', vlt', dst', _, _, hv, hd, rest⟩ := post
  exact ⟨t, (entry_ok_iff .percolator).mpr run, vlt', dst', hv, hd, rest.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Quote soundness together with account non-interference at transaction commit.
Read-only protection includes duplicate-meta privilege merging and accounts absent from `metas`. -/
theorem oracle_amm_quote_noninterference {input : Ptr} {s t : SvmState}
    {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {key : Pubkey}
    (opcode : OpcodeInput 2 input s) (success : OracleAmmMatcher.entrypoint input s = (0, t))
    (readonly : metaIsWritable metas key = false) :
    (∃ (ctx feed lp : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, lp, ix, pid) s ∧
      readPubkey s lp.keyPtr = readPubkey s (ctx.dataPtr + OracleAmmMatcher.AmmOff.lpPfl)) ∧
    (commitTx c metas signers t).accts key = c.accts key := by
  obtain ⟨ctx, feed, lp, ix, pid, d, seq, qty, parsed, hd, _, _, _, pinned, _⟩ :=
    oracle_amm_quote_sound opcode success
  exact ⟨⟨ctx, feed, lp, ix, pid, parsed, hd ▸ pinned⟩, commitTx_readOnly_eq c metas signers t readonly⟩

end Percolator.Verify.TypedEntrypointDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedEntrypointDispatch."
