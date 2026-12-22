/-
  Percolator.Verify.PromiseToken2022Trace: Token-2022 custody (`#180` / `#200` / `#250`) along interleaved traces.
  PROVED here, under exactly the hypotheses written in each statement:
  * §1 Idle steps keep `Inv22` and `Frozen`: slot ticks, foreign programs, and Token-2022 issuer steps,
    generalized via `ChainAcct.isInitToken2022Account` to BOTH 165B base accounts and `≥ 166B` (`≠ 355`)
    extended accounts (including standard mainnet 170B `ImmutableOwner` (`ty = 7`) ATAs).
  * §2 Mint guard on the function compiled `handleInitDex` and `RewardModule.handleInitReward` run
    (`requireCollateralMint`):
      - Strict mode (`allowKyc = false`): no freeze authority and none of the 13 denied extensions.
      - Both modes (`allowKyc = false` AND `allowKyc = true`): `PermanentDelegate` (`ty = 12`) and all
        11 accounting/ABI-breaking extensions are UNCONDITIONALLY rejected (`#250`).
  * §3 Exact committed balance delta (debit, credit, sum) AND verbatim TLV byte `165..len-1` preservation
    of the compiled Token-2022 `TransferChecked` helpers (`tokenTransferChecked` and `tokenTransferCheckedSigned`)
    on BOTH 165B base accounts and 170B `ImmutableOwner` ATAs (`165 ≤ size < 178`).
  * §4 `Token2022Trace` embeds in `ProgramAgaveTrace` of compiled `Core.dispatch`. Reverted transactions
    change nothing.
  * §5 Non-vacuous concrete Token-2022 worlds & 170B `ImmutableOwner` ATA witnesses:
      - Concrete `Inv22` world (`witness_inv22`, `witness_trace`) and concrete 170B `ImmutableOwner`
        user ATA (`ata170UserAcct_is_ata170`) accepted by `ChainAcct.isInitToken2022Account`.
      - Admissible 171B `DefaultAccountState(Initialized)` KYC mint (no `PermanentDelegate`) passes
        `requireCollateralMint ... true`, while the 275B `PermanentDelegate` mint fails under BOTH
        `allowKyc = false` and `allowKyc = true` (`ata170Mint_admitted_and_permDel_rejected`).
      - Mixed 170B `ImmutableOwner` user ATA → 165B base vault deposit (`ata170_deposit_cpi_witness`)
        and 165B base vault → 170B `ImmutableOwner` user ATA withdraw (`ata170_withdraw_cpi_witness`)
        succeed under `token2022CpiHandler` + `token2022_transferChecked_exact_delta`, updating balances
        (`100 → 90`, `20 → 30`) and preserving TLV bytes `165..169` verbatim.
      - Account-level `CpiGuard` (`ty = 11`, `lock_cpi = true`) on deposits and `MemoTransfer` (`ty = 8`,
        `require_incoming_transfer_memos = true`) on withdrawals are NOT supported by `VaultOps`
        (no delegate pre-approval / SPL Memo CPI), and both safely revert in `token2022CpiHandler`
        (`ata170_cpiguard_and_memotransfer_reverts`).
  ASSUMED / OPEN (explicitly documented, not hidden):
  * `Token2022HandlerPres w Scope` (**Gap G11**): universal (`∀ c`, all 21 ops) per-`LiveOp` preservation
    of `Inv22` by successful handler runs inside a caller-chosen `Scope`. `#180` proved it for its
    `Token2022CoreScope` in 13 files that `ca1d7ab` deleted. The universal §4 trace theorems remain
    conditional on `H : Token2022HandlerPres w Scope`. Section 5 proves concrete non-vacuous 170B ATA
    deposit/withdraw CPI witnesses directly.
  * `IssuerRule`: the external Token-2022 program model on the vault token account excludes
    `PermanentDelegate` debits. §2 and `handleInitDex_rejects_permanentDelegate` prove `InitDex`
    unconditionally rejects `PermanentDelegate` (`ty = 12`) at creation under both `allowFreeze = 0`
    and `allowFreeze = 1`. The off-chain runtime assumption is that `spl-token-2022` cannot attach
    `PermanentDelegate` to an already-initialized mint after `InitDex`.
-/
import Percolator.Verify.AbstractToken2022VaultCpi
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.WitnessAuto
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.PromiseToken2022Trace
open LeanSVM LeanSVM.Verify LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify.Token2022Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractToken2022VaultCpi
/-- The global invariant with the vault held in an initialized Token-2022 account (165B base or `≥ 166B`
    non-355 extended layout including 170B `ImmutableOwner` ATAs). -/
abbrev Inv22 (w : TypedWorld) (c : AccountDb) : Prop := TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey
/-- An external-program step of the Agave runtime, in the signer model of `w` (the vault PDA never signs). -/
abbrev ExtStep (w : TypedWorld) (ext : Pubkey) : AccountDb → AccountDb → Prop :=
  AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners
/-! ## 1. Idle steps -/
/-- The vault token account keeps its initialized Token-2022 layout, identity, and authorities,
    and is never debited (freeze and thaw allowed). -/
def VaultKept (a a' : ChainAcct) : Prop :=
  a'.isInitToken2022Account ∧ a'.splMint = a.splMint ∧ a'.splOwner = a.splOwner ∧
  a'.splDelegateOpt = a.splDelegateOpt ∧ a'.splCloseAuthOpt = a.splCloseAuthOpt ∧ a.splAmount.toNat ≤ a'.splAmount.toNat
/-- MODEL of the external Token-2022 program on one token account of an admitted (non-`PermanentDelegate`)
    collateral mint: kept, unless its owner, a set delegate, or a set close authority signed.
    Justified by `InitDex` unconditionally rejecting `PermanentDelegate` (`ty = 12`) under both
    `allowFreeze = 0` and `allowFreeze = 1` (`collateral_mint_kyc_rejects_permanentDelegate`). -/
def IssuerRule (signers : List Pubkey) (a : ChainAcct) (post : Option ChainAcct) : Prop :=
  (∃ a', post = some a' ∧ VaultKept a a') ∨ a.splOwner ∈ signers ∨
  (a.splDelegateOpt ≠ 0 ∧ a.splDelegate ∈ signers) ∨ (a.splCloseAuthOpt ≠ 0 ∧ a.splCloseAuth ∈ signers)
/-- Steps that leave every account alone keep the invariant. -/
theorem tick_preserves {w : TypedWorld} {c c' : AccountDb} (same : c'.accts = c.accts) (inv : Inv22 w c) :
    Inv22 w c' ∧ w.Frozen c c' := by
  unfold TypedWorld.Frozen AuthFrozen
  rw [same]
  exact ⟨by simpa only [TypedChainGlobalInvAtFor, CustodyInv, same] using inv, AuthFrozen.refl _ _ c⟩
private theorem external_core {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey} (ne : ext ≠ w.progId)
    (run : ExtStep w ext c c') (inv : Inv22 w c)
    (vault : ∀ vA, c.accts w.vaultKey = some vA → vA.isInitToken2022Account → vA.splOwner = w.vaultKey →
      vA.splDelegateOpt = 0 → vA.splCloseAuthOpt = 0 → ∃ vA', c'.accts w.vaultKey = some vA' ∧ VaultKept vA vA') :
    Inv22 w c' ∧ w.Frozen c c' := by
  have frame : CustodyFrame (·.isCollateralTokenFor splToken2022ProgId) w c c' := by
    apply CustodyFrame.of_external ne run
    simpa only [isCollateralTokenFor_2022_iff, VaultFrame, VaultKept] using vault
  obtain ⟨post, frozen, -⟩ := frame.preserve inv
  exact ⟨post, frozen⟩
/-- A foreign program (neither Core nor Token-2022) cannot touch Token-2022 custody: Agave owner rule. -/
theorem foreign_preserves {w : TypedWorld} {c c' : AccountDb} {ext : Pubkey} (ne : ext ≠ w.progId)
    (ne22 : ext ≠ splToken2022ProgId) (run : ExtStep w ext c c') (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' :=
  external_core ne run inv fun vA hV hVi _ _ _ =>
    let ⟨lamV, _, hV'⟩ := run.ownerRule w.vaultKey vA hV fun own => ne22 (own.symm.trans hVi.1)
    ⟨{ vA with lamports := lamV }, hV', hVi, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
/-- A Token-2022 step obeying `IssuerRule` keeps custody: the vault PDA cannot sign externally, and the
    invariant says the vault account has no delegate and no close authority. -/
theorem issuer_preserves {w : TypedWorld} {c c' : AccountDb} {signers : List Pubkey}
    (run : ExtStep w splToken2022ProgId c c')
    (valid : ExternalSignersValid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners signers)
    (rule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Account →
      IssuerRule signers a (c'.accts w.vaultKey)) (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' :=
  external_core w.hProgNe2022.symm run inv fun vA hV hVi hOwn hDel hCls => by
    rcases rule vA hV hVi with ⟨a', h, kept⟩ | owned | delegated | closer
    · exact ⟨a', h, kept⟩
    · exact ((valid _ owned) (Or.inl ⟨hOwn ▸ w.hVaultOff, hOwn⟩)).elim
    · exact (delegated.1 hDel).elim
    · exact (closer.1 hCls).elim
/-! ## 2. Mint guard -/
/-- Strict mode (`allowKyc = false`, i.e. `InitDex` with `allowFreeze ≠ 1`): an accepted collateral mint has
    no freeze authority (COption tag at byte 46), and is either a base 82-byte mint or carries none of the
    13 denied extensions at any reachable TLV entry. -/
theorem collateral_mint_custody_safe {mint tokProg : AccountView} {decimals : UInt8} {e₁ e₂ e₃ e₄ : UInt64}
    {s s' : SvmState} (run : requireCollateralMint mint tokProg decimals false e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU32 (AccountView.dataPtr mint + 46) = 0 ∧
    (s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE ∨
      ∀ ty ∈ [TransferFeeConfig, PermanentDelegate, TransferHook, NonTransferable, InterestBearingConfig,
        Pausable, PermissionedBurn, ConfidentialTransferMint, ConfidentialTransferFeeConfig,
        DefaultAccountState, MintCloseAuthority, ConfidentialMintBurn, ScaledUiAmount],
      ∀ payload, ¬ ExtensionAt s (AccountView.dataPtr mint) ty
        (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload) := by
  obtain ⟨-, -, -, -, freeze, base | ⟨-, -, -, -, -, allowed, -⟩⟩ := requireCollateralMint_sound run
  · exact ⟨freeze rfl, Or.inl base⟩
  · exact ⟨freeze rfl, Or.inr fun ty hTy payload entry => Bool.noConfusion
      ((isRejectedMintExtension_forbidden ty hTy).symm.trans (allowed ty payload entry))⟩
/-- Both modes (`allowKyc = false` AND `allowKyc = true`, i.e. BOTH `allowFreeze = 0` and `allowFreeze = 1`
    in `InitDex` and `RewardModule.handleInitReward`): an accepted collateral mint is either a base 82-byte
    mint or carries neither `PermanentDelegate` (`ty = 12`) nor any of the 11 accounting/ABI extensions
    at any reachable TLV entry (`#250`). -/
theorem collateral_mint_kyc_rejects_permanentDelegate {mint tokProg : AccountView} {decimals : UInt8}
    {allowKyc : Bool} {e₁ e₂ e₃ e₄ : UInt64} {s s' : SvmState}
    (run : requireCollateralMint mint tokProg decimals allowKyc e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE ∨
      ∀ ty ∈ [PermanentDelegate, TransferFeeConfig, TransferHook, NonTransferable, InterestBearingConfig,
        Pausable, PermissionedBurn, ConfidentialTransferMint, ConfidentialTransferFeeConfig,
        MintCloseAuthority, ConfidentialMintBurn, ScaledUiAmount],
      ∀ payload, ¬ ExtensionAt s (AccountView.dataPtr mint) ty
        (s.readU64 (mint + ABI.accDataLenOffset) - TLV_START_OFF) TLV_START_OFF payload := by
  by_cases hBase : s.readU64 (mint + ABI.accDataLenOffset) = BASE_MINT_SIZE
  · exact Or.inl hBase
  · refine Or.inr fun ty hTy payload entry => ?_
    rcases List.mem_cons.mp hTy with rfl | hAcc
    · exact requireCollateralMint_rejects_permanentDelegate hBase entry run
    · exact requireCollateralMint_rejects_accounting_extensions hBase
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hAcc ⊢
          rcases hAcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals decide) entry run
/-! ## 3. Exact balance delta and TLV preservation of the compiled Token-2022 transfer -/
section Transfer
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler}
/-- Exact committed delta of moving `amount` from slot `src` to slot `dst`: debit, credit, conserved sum. -/
def ExactDelta (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64) (post : SvmState) : Prop :=
  let bal := fun k => ((commitTx c metas signers post).acctOrEmpty k).splAmount.toNat
  bal (b.key src) + amount.toNat = (b.acct src).splAmount.toNat ∧
  bal (b.key dst) = (b.acct dst).splAmount.toNat + amount.toNat ∧
  bal (b.key src) + bal (b.key dst) = (b.acct src).splAmount.toNat + (b.acct dst).splAmount.toNat
/-- Exact committed delta PLUS size and verbatim TLV byte `165..len-1` preservation on both `src` and `dst`
    (covering both 165B base accounts and 170B mainnet `ImmutableOwner` ATAs, TLV bytes `165..169`). -/
def ExactDeltaAndTlv (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64) (post : SvmState) : Prop :=
  ExactDelta b src dst amount post ∧
  (∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.data.size = (b.acct src).data.size ∧
    ∀ k : Nat, 165 ≤ k → k < (b.acct src).data.size → byteArrayRead a'.data k = byteArrayRead (b.acct src).data k) ∧
  (∃ d', (commitTx c metas signers post).accts (b.key dst) = some d' ∧
    d'.data.size = (b.acct dst).data.size ∧
    ∀ k : Nat, 165 ≤ k → k < (b.acct dst).data.size → byteArrayRead d'.data k = byteArrayRead (b.acct dst).data k)
/-- The committed transfer post-condition conserves the two balances exactly, with no wrap-around. -/
theorem exactDelta_of_post {tokenProg : Pubkey} {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {post : SvmState} (h : CollateralPostGen tokenProg b src dst mint amount post) :
    ExactDelta b src dst amount post := by
  obtain ⟨_, hs, -, -, -, -, -, -, le, eqS, -, -, -⟩ := h.srcCommit
  obtain ⟨_, hd, -, -, -, -, -, -, lt, eqD, -, -, -⟩ := h.dstCommit
  have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
  have add := UInt64.toNat_add (b.acct dst).splAmount amount
  rw [Nat.mod_eq_of_lt lt] at add
  simp only [ExactDelta, Chain.acctOrEmpty, hs, hd, eqS, eqD]
  omega
/-- The committed transfer post-condition conserves balances AND preserves account sizes and TLV suffixes. -/
theorem exactDeltaAndTlv_of_post {tokenProg : Pubkey} {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {post : SvmState} (h : CollateralPostGen tokenProg b src dst mint amount post) :
    ExactDeltaAndTlv b src dst amount post := by
  obtain ⟨a', hs, -, hSzS, -, -, -, -, -, -, -, -, hTlvS⟩ := h.srcCommit
  obtain ⟨d', hd, -, hSzD, -, -, -, -, -, -, -, -, hTlvD⟩ := h.dstCommit
  exact ⟨exactDelta_of_post h, ⟨a', hs, hSzS, hTlvS⟩, ⟨d', hd, hSzD, hTlvD⟩⟩
variable (hp : CpiPolicyAgaveToken2022 pid hCpi) (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
  {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1]) (hSrcDst : src ≠ dst)
  (hTok : b.key 6 = splToken2022ProgId)
  (srcSize : 165 ≤ (b.acct src).data.size ∧ (b.acct src).data.size < 178)
  (dstSize : 165 ≤ (b.acct dst).data.size ∧ (b.acct dst).data.size < 178)
  (srcOwner : (b.acct src).owner = splToken2022ProgId) (dstOwner : (b.acct dst).owner = splToken2022ProgId)
  (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
  (srcWrite : metaIsWritable metas (b.key src) = true) (dstWrite : metaIsWritable metas (b.key dst) = true)
  (srcLive : (b.acct src).lamports ≠ 0) (dstLive : (b.acct dst).lamports ≠ 0)
  {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
  (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
  (hHand0 : s0.cpiHandler = hCpi)
  (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
include hp nd hsrcN hdstN hSrcDst hTok srcSize dstSize srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre
  srcLive dstLive hHand0 hSpHi
/-- Compiled unsigned `TransferChecked` to Token-2022 (deposits, covering 165B base & 170B `ImmutableOwner`
    ATAs): exact committed balance delta and verbatim TLV byte `165..len-1` preservation. -/
theorem tokenTransferChecked_token2022_exact_delta_and_tlv (hSpLo : 376 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    ExactDeltaAndTlv b src dst amount post :=
  exactDeltaAndTlv_of_post (tokenTransferChecked_token2022_commit hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hSpLo hSpHi run)
/-- Compiled unsigned `TransferChecked` to Token-2022 (deposits, 165B base & 170B ATAs): exact committed delta. -/
theorem tokenTransferChecked_token2022_exact_delta (hSpLo : 376 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) : ExactDelta b src dst amount post :=
  (tokenTransferChecked_token2022_exact_delta_and_tlv hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hSpHi hSpLo run).1
/-- Compiled PDA-signed `TransferChecked` to Token-2022 (vault payouts, covering 165B base & 170B
    `ImmutableOwner` ATAs): exact committed balance delta and verbatim TLV byte `165..len-1` preservation. -/
theorem tokenTransferCheckedSigned_token2022_exact_delta_and_tlv {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSpLo : 449 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    ExactDeltaAndTlv b src dst amount post :=
  exactDeltaAndTlv_of_post (tokenTransferCheckedSigned_token2022_commit hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hSpLo hSpHi run)
/-- Compiled PDA-signed `TransferChecked` to Token-2022 (vault payouts, 165B base & 170B ATAs): exact delta. -/
theorem tokenTransferCheckedSigned_token2022_exact_delta {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    (hSpLo : 449 ≤ s0.stackSp.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    ExactDelta b src dst amount post :=
  (tokenTransferCheckedSigned_token2022_exact_delta_and_tlv hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize
    srcOwner dstOwner srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hSpHi hSpLo run).1
end Transfer
/-! ## 4. Interleaved traces of the compiled dispatcher -/
/-- Input-side scope of one live transaction (accounts, authorities, wire layout). -/
abbrev TxScope := LiveOp → AccountDb → List TxAccMeta → List Pubkey → ByteArray → Prop
/-- ASSUMED interface (Gap G11, see the file header): inside `Scope`, every successful compiled handler run
    under the mixed-token CPI policy keeps the Token-2022 invariant. No post-state fact is assumed about
    failed runs. -/
def Token2022HandlerPres (w : TypedWorld) (Scope : TxScope) : Prop :=
  ∀ (o : LiveOp) (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (hCpi : VerifyCpiHandler) (post : SvmState), AgaveTxBounds c metas signers ix →
    CpiPolicyAgaveToken2022 w.progId hCpi →
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers → Scope o c metas signers ix →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post → Inv22 w c →
    Inv22 w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post)
/-- One step: slot tick, foreign program, Token-2022 issuer step, or ANY `Core.dispatch` transaction under the
    mixed-token CPI policy. Only a SUCCESSFUL dispatch owes `Scope`, so reverted transactions are free. -/
inductive Token2022Step (w : TypedWorld) (Scope : TxScope) : AccountDb → AccountDb → Prop where
  | tick {c c' : AccountDb} (mono : c.slot.toNat ≤ c'.slot.toNat) (same : c'.accts = c.accts) :
      Token2022Step w Scope c c'
  | foreign {c c' : AccountDb} (ext : Pubkey) (ne : ext ≠ w.progId) (ne22 : ext ≠ splToken2022ProgId)
      (run : ExtStep w ext c c') : Token2022Step w Scope c c'
  | issuer {c c' : AccountDb} (signers : List Pubkey) (run : ExtStep w splToken2022ProgId c c')
      (valid : ExternalSignersValid w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners signers)
      (rule : ∀ a, c.accts w.vaultKey = some a → a.isInitToken2022Account →
        IssuerRule signers a (c'.accts w.vaultKey)) : Token2022Step w Scope c c'
  | tx (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
      (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (sign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
      (scope : ∀ o post, Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
        o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post →
        Scope o c metas signers ix) :
      Token2022Step w Scope c (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi)
/-- Interleaved multi-transaction traces. -/
inductive Token2022Trace (w : TypedWorld) (Scope : TxScope) : List AccountDb → AccountDb → AccountDb → Prop where
  | refl (c : AccountDb) : Token2022Trace w Scope [] c c
  | step {log c0 c1 c2} (pre : Token2022Trace w Scope log c0 c1) (next : Token2022Step w Scope c1 c2) :
      Token2022Trace w Scope (log ++ [c2]) c0 c2
/-- Every such trace is a `ProgramAgaveTrace` of the compiled `Core.dispatch`. -/
theorem Token2022Trace.toAgave {w : TypedWorld} {Scope : TxScope} {log c0 cN}
    (tr : Token2022Trace w Scope log c0 cN) : w.AgaveTrace c0 cN := by
  induction tr with
  | refl => exact .refl _
  | step _ next ih =>
    cases next with
    | tick mono same => exact .step ih (.tick mono same)
    | foreign ext ne _ run => exact .step ih (.externalTx ext ne run)
    | issuer _ run _ _ => exact .step ih (.externalTx _ w.hProgNe2022.symm run)
    | tx metas signers ix hCpi bounds policy sign _ =>
      exact .step ih (.matcherTx _ metas signers ix hCpi policy.toAgave True.intro bounds sign)
/-- Single-step preservation. A reverted transaction leaves the chain as it was. -/
theorem token2022_step_preserves_globalInv {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {c c' : AccountDb} (step : Token2022Step w Scope c c') (inv : Inv22 w c) : Inv22 w c' ∧ w.Frozen c c' := by
  cases step with
  | tick _ same => exact tick_preserves same inv
  | foreign _ ne ne22 run => exact foreign_preserves ne ne22 run inv
  | issuer _ run valid rule => exact issuer_preserves run valid rule inv
  | tx metas signers ix hCpi bounds policy sign scope =>
    unfold executeChainTxnWithCpi
    dsimp only
    cases run : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) with
    | err _ _ => exact ⟨inv, AuthFrozen.refl _ _ _⟩
    | ok _ post =>
      obtain ⟨o, _, _, _, _, _, _, _, _, hRun⟩ := dispatch_ok_exists_op run
      exact H o c metas signers ix hCpi post bounds policy sign (scope o post run hRun) hRun inv
/-- `#180` headline: the Token-2022 invariant and the frozen authorities survive every interleaved trace. -/
theorem token2022_trace_preserves_globalInv {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {log c0 cN} (tr : Token2022Trace w Scope log c0 cN) (h0 : Inv22 w c0) :
    Inv22 w cN ∧ w.FrozenAlong id log c0 cN := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _⟩
  | step _ next ih =>
    exact (token2022_step_preserves_globalInv H next (ih h0).1).imp_right
      (w.frozen_snoc (post := id) (ih h0).2)
/-- Custody under `Inv22`: liabilities are exactly the recorded vault balance, backed by the Token-2022
    account, which the vault PDA owns with no delegate and no close authority. -/
def Custody22 (w : TypedWorld) (c : AccountDb) : Prop :=
  w.liabilities c = w.vaultBal c ∧ w.vaultBal c ≤ w.splBal c ∧
  (c.acctOrEmpty w.vaultKey).owner = splToken2022ProgId ∧ (c.acctOrEmpty w.vaultKey).splOwner = w.vaultKey ∧
  (c.acctOrEmpty w.vaultKey).splDelegateOpt = 0 ∧ (c.acctOrEmpty w.vaultKey).splCloseAuthOpt = 0
theorem inv22_custody {w : TypedWorld} {c : AccountDb} (inv : Inv22 w c) : Custody22 w c := by
  obtain ⟨dA, vA, hD, _, _, hBk, hV, hVi, _, hOwn, hDel, hCls, hBack, _, _⟩ := inv
  unfold Custody22 TypedWorld.liabilities TypedWorld.vaultBal TypedWorld.splBal Chain.acctOrEmpty
  rw [hD, hV]
  exact ⟨hBk, hBack, ((isCollateralTokenFor_2022_iff vA).mp hVi).1, hOwn, hDel, hCls⟩
/-- Solvency and custody at the end of every interleaved trace (relative to `H`). -/
theorem token2022_trace_custody {w : TypedWorld} {Scope : TxScope} (H : Token2022HandlerPres w Scope)
    {log c0 cN} (tr : Token2022Trace w Scope log c0 cN) (h0 : Inv22 w c0) : Custody22 w cN :=
  inv22_custody (token2022_trace_preserves_globalInv H tr h0).1
/-! ## 5. Non-vacuity: concrete Token-2022 worlds & 170B `ImmutableOwner` ATA compiled witnesses -/
/-- A typed DEX record (`PDEX` magic, vault PDA at byte 40, all buckets zero). -/
def witnessDex : ChainAcct where
  key := concreteTypedWorld.dexKey
  owner := concreteTypedWorld.progId
  lamports := 1
  data := ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 36 0 ++
    (pubkeyToBytes concreteTypedWorld.vaultKey).toArray ++ Array.replicate 64 0⟩
/-- An initialized base Token-2022 account owned by the vault PDA (state byte 108 = 1). -/
def witnessVault : ChainAcct where
  key := concreteTypedWorld.vaultKey
  owner := splToken2022ProgId
  lamports := 1
  data := ⟨Array.replicate 32 0 ++ (pubkeyToBytes concreteTypedWorld.vaultKey).toArray ++
    Array.replicate 44 0 ++ #[1] ++ Array.replicate 56 0⟩
/-- The two-account database at slot `slot`. -/
def witnessDb (slot : UInt64) : AccountDb := WitnessAuto.mkChain slot [witnessDex, witnessVault]
theorem witness_inv22 (slot : UInt64) : Inv22 concreteTypedWorld (witnessDb slot) := by
  have other {k a} (h : [witnessDex, witnessVault].find? (·.key == k) = some a) (size : a.data.size ≠ 136) :
      a.owner ≠ concreteTypedWorld.progId := by
    rcases List.mem_cons.mp (List.mem_of_find?_eq_some h) with rfl | m
    · exact absurd (by decide +kernel) size
    · exact List.mem_singleton.mp m ▸ by decide +kernel
  exact ⟨witnessDex, witnessVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    show _ + _ + _ + _ + _ = _ by decide +kernel, rfl,
    (isCollateralTokenFor_2022_iff _).mpr
      (ChainAcct.isInitToken2022Account.of_base165 ⟨rfl, by decide +kernel, Or.inl (by decide +kernel)⟩),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun k a h m _ => absurd m.1 (other h (m.2.1 ▸ by decide)),
    fun k a h p _ => absurd p.1 (other h (p.2.1 ▸ by decide))⟩
/-- The trace theorem run on a one-tick trace with the empty scope `False`, where the interface is trivial. -/
theorem witness_trace : Token2022Trace concreteTypedWorld (fun _ _ _ _ _ => False)
      [witnessDb 1] (witnessDb 0) (witnessDb 1) ∧
    Inv22 concreteTypedWorld (witnessDb 1) ∧ concreteTypedWorld.splBal (witnessDb 1) = 0 :=
  have tr : Token2022Trace concreteTypedWorld (fun _ _ _ _ _ => False)
      [witnessDb 1] (witnessDb 0) (witnessDb 1) :=
    .step (.refl _) (.tick (by decide) rfl)
  ⟨tr, (token2022_trace_preserves_globalInv (fun _ _ _ _ _ _ _ _ _ _ no => no.elim) tr (witness_inv22 0)).1,
    by decide +kernel⟩
/-! ### 5b. Admissible-mint 170B `ImmutableOwner` ATA deposit + withdraw & boundary witnesses -/
def ata170UserKey : Pubkey := ⟨0xA2, 0, 0, 0⟩
def ata170UserTokKey : Pubkey := ⟨0xA3, 0, 0, 0⟩
def ata170MintKey : Pubkey := ⟨0xA4, 0, 0, 0⟩
/-- Standard mainnet 170-byte `ImmutableOwner` (`ty = 7`, len `0`) Token-2022 user ATA. -/
def ata170UserAcct : ChainAcct where
  key := ata170UserTokKey
  owner := splToken2022ProgId
  lamports := 2_039_280
  data := ⟨Array.ofFn fun k : Fin 170 =>
    if k.val < 32 then pubkeyByte ata170MintKey k.val
    else if k.val < 64 then pubkeyByte ata170UserKey (k.val - 32)
    else if k.val < 72 then u64Byte 100 (k.val - 64)
    else if k.val = 108 then 1
    else if k.val = 165 then ACCT_TYPE_ACCOUNT
    else if k.val = 166 then 7 else 0⟩
/-- `ata170UserAcct` is a real 170-byte `ImmutableOwner` Token-2022 ATA accepted by `isInitToken2022Account`. -/
theorem ata170UserAcct_is_ata170 :
    ata170UserAcct.isInitToken2022Ata170 ∧ ata170UserAcct.isInitToken2022Account ∧
    ata170UserAcct.isCollateralTokenFor splToken2022ProgId := by
  have h170 : ata170UserAcct.isInitToken2022Ata170 :=
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, Or.inl (by decide +kernel)⟩
  have hAcc := ChainAcct.isInitToken2022Account.of_ata170 h170
  exact ⟨h170, hAcc, (isCollateralTokenFor_2022_iff _).mpr hAcc⟩
private abbrev kyc171MintSlot : AccountView := ACC_MEM_LO + 4096
private abbrev kyc171TokSlot : AccountView := ACC_MEM_LO + 4096 * 4
/-- Patch `Token2022Cpi.fixtureMem false` to carry an admissible 171-byte `DefaultAccountState(Initialized)`
    KYC mint (NO `PermanentDelegate`) in slot 1 and the canonical Token-2022 program in slot 4, plus
    either a 170B `ImmutableOwner` ATA in `src` (deposit: `170B → 165B`) or `dst` (withdraw: `165B → 170B`). -/
private def mkKyc171Mem (ataSlot : Nat) : UInt64 → UInt8 :=
  let m := Token2022Cpi.ata170Mem (Token2022Cpi.fixtureMem false) ataSlot
  let mintData := AccountView.dataPtr kyc171MintSlot
  let m := memWriteU8 m kyc171MintSlot ABI.nonDupMarker
  let m := memWriteU64 m (kyc171MintSlot + ABI.accDataLenOffset) 171
  let m := memWriteU32 m (mintData + 46) 0
  let m := memWriteU8 m (mintData + 170) 1
  let m := memWriteU8 m kyc171TokSlot ABI.nonDupMarker
  Token2022Cpi.writeKey m (AccountView.keyPtr kyc171TokSlot) splToken2022ProgId
private def kyc171Ata0 : CpiAccountInfo := { Token2022Cpi.fixtureInfo 0 171 with dataLen := 170 }
private def kyc171Ata2 : CpiAccountInfo := { Token2022Cpi.fixtureInfo 2 171 with dataLen := 170 }
private def kyc171DepInv : CpiInvocation :=
  { Token2022Cpi.fixtureInv false 171 with
    infos := [kyc171Ata0, Token2022Cpi.fixtureInfo 1 171, Token2022Cpi.fixtureInfo 2 171,
      Token2022Cpi.fixtureInfo 3 171] }
private def kyc171WdrInv : CpiInvocation :=
  { Token2022Cpi.fixtureInv false 171 with
    infos := [Token2022Cpi.fixtureInfo 0 171, Token2022Cpi.fixtureInfo 1 171, kyc171Ata2,
      Token2022Cpi.fixtureInfo 3 171] }
/-- Admissible 171B `DefaultAccountState(Initialized)` KYC mint (no `PermanentDelegate`) passes
    `requireCollateralMint ... true`, while the 275B `PermanentDelegate` fixture mint is rejected
    under BOTH `allowKyc = false` and `allowKyc = true` (`#250`). -/
theorem ata170Mint_admitted_and_permDel_rejected :
    let permMem := memWriteU8
      (Token2022Cpi.writeKey (memWriteU8 (Token2022Cpi.fixtureMem false) kyc171MintSlot ABI.nonDupMarker)
        (AccountView.keyPtr kyc171TokSlot) splToken2022ProgId)
      kyc171TokSlot ABI.nonDupMarker
    (match requireCollateralMint kyc171MintSlot kyc171TokSlot 6 true 1 1 1 1 { mem := mkKyc171Mem 0 } with
      | .ok () _ => true | .err _ _ => false) = true ∧
    (∀ s', requireCollateralMint kyc171MintSlot kyc171TokSlot 6 false 1 1 1 1 { mem := permMem } ≠ .ok () s') ∧
    (∀ s', requireCollateralMint kyc171MintSlot kyc171TokSlot 6 true 1 1 1 1 { mem := permMem } ≠ .ok () s') := by
  have hOk : (match requireCollateralMint kyc171MintSlot kyc171TokSlot 6 true 1 1 1 1 { mem := mkKyc171Mem 0 } with
      | .ok () _ => true | .err _ _ => false) = true := by decide +kernel
  let permMem := memWriteU8
    (Token2022Cpi.writeKey (memWriteU8 (Token2022Cpi.fixtureMem false) kyc171MintSlot ABI.nonDupMarker)
      (AccountView.keyPtr kyc171TokSlot) splToken2022ProgId)
    kyc171TokSlot ABI.nonDupMarker
  have hRejF : (match requireCollateralMint kyc171MintSlot kyc171TokSlot 6 false 1 1 1 1 { mem := permMem } with
      | .ok () _ => false | .err _ _ => true) = true := by decide +kernel
  have hRejT : (match requireCollateralMint kyc171MintSlot kyc171TokSlot 6 true 1 1 1 1 { mem := permMem } with
      | .ok () _ => false | .err _ _ => true) = true := by decide +kernel
  refine ⟨hOk, fun s' h => ?_, fun s' h => ?_⟩
  · rw [h] at hRejF
    cases hRejF
  · rw [h] at hRejT
    cases hRejT
/-- Deposit-direction witness (`170B ImmutableOwner user ATA → 165B base DexVault` on the admissible 171B
    KYC mint): `token2022CpiHandler` and `token2022_transferChecked_exact_delta` transfer `10` tokens
    (`src: 100 → 90`, `dst: 20 → 30`) while preserving user ATA TLV bytes `165..169` verbatim. -/
theorem ata170_deposit_cpi_witness :
    let m := mkKyc171Mem 0
    let res := token2022CpiHandler m kyc171DepInv
    res.1 = 0 ∧
    (memReadU64 res.2 (kyc171Ata0.dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 ((Token2022Cpi.fixtureInfo 2 171).dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, 165 ≤ k → k < 170 →
      res.2 (kyc171Ata0.dataPtr + UInt64.ofNat k) = m (kyc171Ata0.dataPtr + UInt64.ofNat k)) ∧
    res.2 (kyc171Ata0.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    SvmState.readU16 { mem := res.2 } (kyc171Ata0.dataPtr + 166) = ImmutableOwner ∧
    SvmState.readU16 { mem := res.2 } (kyc171Ata0.dataPtr + 168) = 0 := by
  have hRc : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).1 = 0 := by decide +kernel
  have hOk : token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv =
      (0, (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2) := Prod.ext hRc rfl
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, hSrcBytes, _, _⟩ :=
    token2022_transferChecked_exact_delta (mem := mkKyc171Mem 0) (inv := kyc171DepInv)
      ((isToken2022InvB_iff _ _).mp (by decide +kernel)) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) hOk
  have hPreS : (memReadU64 (mkKyc171Mem 0) (kyc171Ata0.dataPtr + 64)).toNat = 100 := by decide +kernel
  have hPreD : (memReadU64 (mkKyc171Mem 0) ((Token2022Cpi.fixtureInfo 2 171).dataPtr + 64)).toNat = 20 := by
    decide +kernel
  have hAmt : (memReadU64 (mkKyc171Mem 0) (kyc171DepInv.dataPtr + 1)).toNat = 10 := by decide +kernel
  have hTlv : ∀ k : Nat, 165 ≤ k → k < 170 →
      (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + UInt64.ofNat k) =
        mkKyc171Mem 0 (kyc171Ata0.dataPtr + UInt64.ofNat k) :=
    fun k hk hlt => hSrcBytes k (Or.inr (Or.inr ⟨by omega, hlt⟩))
  have h165 : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + 165) =
      ACCT_TYPE_ACCOUNT := (hTlv 165 (by decide) (by decide)).trans (by decide +kernel)
  have h166 : SvmState.readU16 { mem := (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 }
      (kyc171Ata0.dataPtr + 166) = ImmutableOwner := by
    have b0 : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + 166) =
        mkKyc171Mem 0 (kyc171Ata0.dataPtr + 166) := hTlv 166 (by decide) (by decide)
    have b1 : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + 167) =
        mkKyc171Mem 0 (kyc171Ata0.dataPtr + 167) := hTlv 167 (by decide) (by decide)
    have hPre : SvmState.readU16 { mem := mkKyc171Mem 0 } (kyc171Ata0.dataPtr + 166) = ImmutableOwner := by
      decide +kernel
    unfold SvmState.readU16 at hPre ⊢
    dsimp only at hPre ⊢
    rw [UInt64.add_assoc, show (166 : UInt64) + 1 = 167 from rfl, b0, b1]
    rw [UInt64.add_assoc, show (166 : UInt64) + 1 = 167 from rfl] at hPre
    exact hPre
  have h168 : SvmState.readU16 { mem := (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 }
      (kyc171Ata0.dataPtr + 168) = 0 := by
    have b0 : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + 168) =
        mkKyc171Mem 0 (kyc171Ata0.dataPtr + 168) := hTlv 168 (by decide) (by decide)
    have b1 : (token2022CpiHandler (mkKyc171Mem 0) kyc171DepInv).2 (kyc171Ata0.dataPtr + 169) =
        mkKyc171Mem 0 (kyc171Ata0.dataPtr + 169) := hTlv 169 (by decide) (by decide)
    have hPre : SvmState.readU16 { mem := mkKyc171Mem 0 } (kyc171Ata0.dataPtr + 168) = 0 := by decide +kernel
    unfold SvmState.readU16 at hPre ⊢
    dsimp only at hPre ⊢
    rw [UInt64.add_assoc, show (168 : UInt64) + 1 = 169 from rfl, b0, b1]
    rw [UInt64.add_assoc, show (168 : UInt64) + 1 = 169 from rfl] at hPre
    exact hPre
  exact ⟨hRc, by omega, by omega, hTlv, h165, h166, h168⟩
/-- Withdraw-direction witness (`165B base DexVault → 170B ImmutableOwner user ATA` on the admissible 171B
    KYC mint): `token2022CpiHandler` and `token2022_transferChecked_exact_delta` transfer `10` tokens
    (`src: 100 → 90`, `dst: 20 → 30`) while preserving user ATA TLV bytes `165..169` verbatim. -/
theorem ata170_withdraw_cpi_witness :
    let m := mkKyc171Mem 2
    let res := token2022CpiHandler m kyc171WdrInv
    res.1 = 0 ∧
    (memReadU64 res.2 ((Token2022Cpi.fixtureInfo 0 171).dataPtr + 64)).toNat = 90 ∧
    (memReadU64 res.2 (kyc171Ata2.dataPtr + 64)).toNat = 30 ∧
    (∀ k : Nat, 165 ≤ k → k < 170 →
      res.2 (kyc171Ata2.dataPtr + UInt64.ofNat k) = m (kyc171Ata2.dataPtr + UInt64.ofNat k)) ∧
    res.2 (kyc171Ata2.dataPtr + 165) = ACCT_TYPE_ACCOUNT ∧
    SvmState.readU16 { mem := res.2 } (kyc171Ata2.dataPtr + 166) = ImmutableOwner ∧
    SvmState.readU16 { mem := res.2 } (kyc171Ata2.dataPtr + 168) = 0 := by
  have hRc : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).1 = 0 := by decide +kernel
  have hOk : token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv =
      (0, (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2) := Prod.ext hRc rfl
  obtain ⟨_, _, _, _, hSrcBal, hDstBal, _, hDstBytes, _⟩ :=
    token2022_transferChecked_exact_delta (mem := mkKyc171Mem 2) (inv := kyc171WdrInv)
      ((isToken2022InvB_iff _ _).mp (by decide +kernel)) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) hOk
  have hPreS : (memReadU64 (mkKyc171Mem 2) ((Token2022Cpi.fixtureInfo 0 171).dataPtr + 64)).toNat = 100 := by
    decide +kernel
  have hPreD : (memReadU64 (mkKyc171Mem 2) (kyc171Ata2.dataPtr + 64)).toNat = 20 := by decide +kernel
  have hAmt : (memReadU64 (mkKyc171Mem 2) (kyc171WdrInv.dataPtr + 1)).toNat = 10 := by decide +kernel
  have hTlv : ∀ k : Nat, 165 ≤ k → k < 170 →
      (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + UInt64.ofNat k) =
        mkKyc171Mem 2 (kyc171Ata2.dataPtr + UInt64.ofNat k) :=
    fun k hk hlt => hDstBytes k (Or.inr ⟨by omega, hlt⟩)
  have h165 : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + 165) =
      ACCT_TYPE_ACCOUNT := (hTlv 165 (by decide) (by decide)).trans (by decide +kernel)
  have h166 : SvmState.readU16 { mem := (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 }
      (kyc171Ata2.dataPtr + 166) = ImmutableOwner := by
    have b0 : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + 166) =
        mkKyc171Mem 2 (kyc171Ata2.dataPtr + 166) := hTlv 166 (by decide) (by decide)
    have b1 : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + 167) =
        mkKyc171Mem 2 (kyc171Ata2.dataPtr + 167) := hTlv 167 (by decide) (by decide)
    have hPre : SvmState.readU16 { mem := mkKyc171Mem 2 } (kyc171Ata2.dataPtr + 166) = ImmutableOwner := by
      decide +kernel
    unfold SvmState.readU16 at hPre ⊢
    dsimp only at hPre ⊢
    rw [UInt64.add_assoc, show (166 : UInt64) + 1 = 167 from rfl, b0, b1]
    rw [UInt64.add_assoc, show (166 : UInt64) + 1 = 167 from rfl] at hPre
    exact hPre
  have h168 : SvmState.readU16 { mem := (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 }
      (kyc171Ata2.dataPtr + 168) = 0 := by
    have b0 : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + 168) =
        mkKyc171Mem 2 (kyc171Ata2.dataPtr + 168) := hTlv 168 (by decide) (by decide)
    have b1 : (token2022CpiHandler (mkKyc171Mem 2) kyc171WdrInv).2 (kyc171Ata2.dataPtr + 169) =
        mkKyc171Mem 2 (kyc171Ata2.dataPtr + 169) := hTlv 169 (by decide) (by decide)
    have hPre : SvmState.readU16 { mem := mkKyc171Mem 2 } (kyc171Ata2.dataPtr + 168) = 0 := by decide +kernel
    unfold SvmState.readU16 at hPre ⊢
    dsimp only at hPre ⊢
    rw [UInt64.add_assoc, show (168 : UInt64) + 1 = 169 from rfl, b0, b1]
    rw [UInt64.add_assoc, show (168 : UInt64) + 1 = 169 from rfl] at hPre
    exact hPre
  exact ⟨hRc, by omega, by omega, hTlv, h165, h166, h168⟩
/-- Honest boundary witness (`CpiGuard` `ty = 11` and `MemoTransfer` `ty = 8`): both unsupported account-level
    extensions safely reject the Token-2022 CPI (`rc = 1`) rather than mutating balances:
    - `CpiGuard` (`lock_cpi = true`) blocks owner-signed in-CPI deposits unless a delegate is pre-approved.
    - `MemoTransfer` (`require_incoming_transfer_memos = true`) blocks withdrawals because `VaultOps` emits
      no prior SPL Memo CPI. -/
theorem ata170_cpiguard_and_memotransfer_reverts :
    (token2022CpiHandler (Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 0 11 1)
      (Token2022Cpi.ext171Inv 0)).1 = 1 ∧
    (token2022CpiHandler (Token2022Cpi.ext171Mem (Token2022Cpi.fixtureMem false) 2 8 1)
      (Token2022Cpi.ext171Inv 2)).1 = 1 :=
  ⟨token2022CpiHandler_cpiguard_rejects_owner_cpi, token2022CpiHandler_memotransfer_rejects_no_memo⟩
end Percolator.Verify.PromiseToken2022Trace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseToken2022Trace."
