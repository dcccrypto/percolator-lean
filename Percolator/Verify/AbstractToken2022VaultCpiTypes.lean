import LeanSVM.Verify.AccountFunding
import LeanSVM.Verify.SlotFrameAuto
import Percolator.Verify.AbstractTradeAndLiqSpecs
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.TypedToken2022Guard
/-- The sum is in `Nat`, so conservation cannot hold by wrapping a bucket total. -/
def Conserves (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
/-- Wire slots for the counterparty token account, quote mint, and vault. -/
structure TransferSlots where
  counterparty : Fin 7
  mint : Fin 7
  vault : Fin 7
def vaultSlots : TransferSlots := ⟨3, 4, 5⟩
def rewardSlots : TransferSlots := ⟨5, 3, 4⟩
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
/-- Scope of LeanSVM's balance readback for SPL Token v1 transfers. -/
structure StandardTransfer (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  source : (b.acct src).isInitSplTokenV1
  destination : (b.acct dst).isInitSplTokenV1
  noDelegate : (b.acct src).splDelegateOpt = 0
  nonNative : (b.acct src).splIsNative = 0
  mintSize : 82 ≤ (b.acct mint).data.size
/-- Common authority and account bindings recovered from a successful handler. -/
structure Authorization (b : Slots c metas signers ix pid) (slots : TransferSlots) : Prop where
  signer : b.key 2 ∈ signers
  tokenProgram : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  quoteMint : b.key slots.mint = (Dex.read b.sPre (b.dataPtr 0)).quoteMint
  vault : b.key slots.vault = (Dex.read b.sPre (b.dataPtr 0)).vaultPda
  mintOwner : (b.acct slots.mint).owner = b.key 6
  vaultOwner : (b.acct slots.vault).owner = b.key 6
  distinctTokenAccounts : b.key slots.counterparty ≠ b.key slots.vault
/-- Record updates and token balances, read back from the successful transaction. -/
structure VaultPost {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (post : SvmState) : Prop where
  dex : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  state : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  conservation : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  debit : ∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a.splAmount = (b.acct src).splAmount - amount
  credit : ∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a.splAmount = (b.acct dst).splAmount + amount
  untouched : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst →
    c.accts k = some a → (commitTx c metas signers post).accts k = some a
export LeanSVM.Verify.SlotFrameAuto (StateSlot)
theorem readCpi {α : Type} (read : SvmState → Ptr → α) (b : Slots c metas signers ix pid) (p : Ptr)
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : read (b.sPreCpi hCpi) p = read b.sPre p :=
  SlotFrameAuto.readCpi read b p same
theorem keyAt (b : Slots c metas signers ix pid) (i : Fin 7) (nd : b.nonDup i = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
  SlotFrameAuto.keyAt b i nd
theorem linkKey {α : Type} (read : SvmState → Ptr → α) (fld : α → Pubkey)
    {b : Slots c metas signers ix pid} {i j : Fin 7} (nd : b.nonDup i = true)
    (eq : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) =
      fld (read (b.sPreCpi hCpi) (b.dataPtr j.val)))
    (same : ∀ (s : SvmState) h p, read {s with cpiHandler := h} p = read s p := by
      intros
      rfl) : fld (read b.sPre (b.dataPtr j.val)) = b.key i :=
  SlotFrameAuto.linkKey read fld nd eq same
theorem writes_join {b : Slots c metas signers ix pid} {s t u : SvmState}
    {xs ys : List (Fin 7)} (h : MemStackOr s t (TxCommitFrame.dirtyData b xs))
    (g : MemStackOr t u (TxCommitFrame.dirtyData b ys)) : MemStackOr s u (TxCommitFrame.dirtyData b (xs ++ ys)) :=
  SlotFrameAuto.writes_join h g
theorem slotPrefix {b : Slots c metas signers ix pid} {i : Fin 7} {w : UInt64}
    (fits : w.toNat ≤ 88 + ABI.maxPermittedDataIncrease.toNat := by decide) :
    FrameAuto.WithinSlot b i (b.slotPtr i.val) w :=
  FrameAuto.slot_base_span (by
    unfold FrameAuto.slotSize
    omega)
theorem callerFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) (i : Fin 7)
    {s : SvmState} (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) :
    (accCallerSigner s (b.slotPtr i.val) = true ↔ b.key i ∈ signers) ∧
    (accCallerWritable s (b.slotPtr i.val) = true ↔ metaIsWritable metas (b.key i) = true) :=
  SlotFrameAuto.callerFlags b i (nd i) priv
/-- Canonical Token-2022 runtime guard: Token-2022 CPIs never grow account `data_len` past entry
    `info.dataLen` and never assign or reassign an account's `owner` to `progId`. -/
abbrev Token2022RuntimeGuard := Token2022NoOwnerEscalation
/-- A positive data length rules out the empty-account fallback at this key. -/
theorem present_of_data_size_pos {c : Chain} {k : Pubkey} (pos : 0 < (c.acctOrEmpty k).data.size) :
    c.accts k = some (c.acctOrEmpty k) :=
  SlotFrameAuto.present_of_data_size_pos pos
theorem token_slot_present {b : Slots c metas signers ix pid} {i : Fin 7}
    (h : (b.acct i).data.size = 165) : c.accts (b.key i) = some (b.acct i) :=
  SlotFrameAuto.token_slot_present h
/-- Pre-state facts about the two state slots, common to all vault handlers. -/
structure PreGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (stSz : UInt64) (stMagic : UInt32) : Prop where
  dexOwner : (b.acct 0).owner = pid
  dexSize : (b.acct 0).data.size = Dex.size.toNat
  dexMagic : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX
  dexRead : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0)
  stOwner : (b.acct 1).owner = pid
  stSize : (b.acct 1).data.size = stSz.toNat
  stMagic : byteArrayReadU32 (b.acct 1).data 0 = stMagic
  stRead : codec.readBytes (b.acct 1).data = codec.read b.sPre (b.dataPtr 1)
  dexPresent : c.accts (b.key 0) = some (b.acct 0)
  stPresent : c.accts (b.key 1) = some (b.acct 1)
/-- A classic SPL transfer writes `data[64,129)` of the source, `data[64,72)` of the destination and both lamport
    fields, so the close-authority tag `data[129,133)` of either token account is unchanged. -/
theorem closeAuth_kept (b : Slots c metas signers ix pid) {src dst i : Fin 7} (ns : b.nonDup src = true)
    (nd : b.nonDup dst = true) (hne : src ≠ dst) (hi : i = src ∨ i = dst)
    {s t : SvmState} (frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x → t.mem x = s.mem x) :
    t.readU32 (b.dataPtr i.val + 129) = s.readU32 (b.dataPtr i.val + 129) := by
  have iS := b.slot_info ns
  have iD := b.slot_info nd
  have disj := TxCommitFrame.slotDisjoint hne ns nd
  have lit : (4 : UInt64).toNat = 4 ∧ (8 : UInt64).toNat = 8 ∧ (64 : UInt64).toNat = 64 ∧ (65 : UInt64).toNat = 65 ∧
    (129 : UInt64).toNat = 129 ∧ ABI.accLamportsOffset.toNat = 72 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 := by
    decide
  have dS := dataPtr_toNat_of_lt (a := b.slotPtr src.val) (by omega)
  have dD := dataPtr_toNat_of_lt (a := b.slotPtr dst.val) (by omega)
  have s64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr src.val)) (b := 64) (by omega)
  have d64 := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr dst.val)) (b := 64) (by omega)
  have s129 := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr src.val)) (b := 129) (by omega)
  have d129 := u64_add_toNat_noWrap (a := AccountView.dataPtr (b.slotPtr dst.val)) (b := 129) (by omega)
  have sLam := u64_add_toNat_noWrap (a := b.slotPtr src.val) (b := ABI.accLamportsOffset) (by omega)
  have dLam := u64_add_toNat_noWrap (a := b.slotPtr dst.val) (b := ABI.accLamportsOffset) (by omega)
  unfold TxCommitFrame.SlotDisjoint at disj
  change t.readU32 (AccountView.dataPtr (b.slotPtr i.val) + 129) =
    s.readU32 (AccountView.dataPtr (b.slotPtr i.val) + 129)
  rcases hi with h | h
  all_goals
    subst h
    refine readU32_eq_of_memEqRange (by omega) fun x hx => frame x ?_ ?_
    all_goals
      unfold SplTransferFootprintGen inSpan at *
      omega
/-- SPL Token v1 specific pre/post account facts when `b.key 6 = splTokenProgId`. -/
structure SplPostGen (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0 ∧
    a'.splCloseAuthOpt = (b.acct src).splCloseAuthOpt
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0 ∧
    a'.splCloseAuthOpt = (b.acct dst).splCloseAuthOpt
  credit : (splBalance b.sPre (b.slotPtr dst.val)).toNat + amount.toNat =
    (splBalance post (b.slotPtr dst.val)).toNat
  accounting : (b.acct 0).data.size ≠ 165 → (b.acct 1).data.size ≠ 165 →
    NativeAccounting c (commitTx c metas signers post)
/-- Token-2022 changes balances and the ordinary delegate allowance/option, never lamports. -/
def Token2022TransferFootprint (source dest : AccountView) (x : Ptr) : Prop :=
  inSpan (source.dataPtr + 64) 8 x ∨ inSpan (dest.dataPtr + 64) 8 x ∨
  inSpan (source.dataPtr + 72) 36 x ∨ inSpan (source.dataPtr + 121) 8 x
def CollateralTransferFootprint (tokenProg : Pubkey) (source dest : AccountView) (x : Ptr) : Prop :=
  if tokenProg = splToken2022ProgId then Token2022TransferFootprint source dest x
  else SplTransferFootprintGen source dest x
structure CollateralPostGen (tokenProg : Pubkey) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ CollateralTransferFootprint tokenProg (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : 165 ≤ (b.acct src).data.size ∧ (b.acct src).data.size < 178
  dstSize : 165 ≤ (b.acct dst).data.size ∧ (b.acct dst).data.size < 178
  srcOwner : (b.acct src).owner = tokenProg
  dstOwner : (b.acct dst).owner = tokenProg
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = (b.acct src).data.size ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0 ∧
    a'.splCloseAuthOpt = (b.acct src).splCloseAuthOpt ∧
    (∀ k : Nat, 165 ≤ k → k < (b.acct src).data.size → byteArrayRead a'.data k = byteArrayRead (b.acct src).data k)
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = (b.acct dst).data.size ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0 ∧
    a'.splCloseAuthOpt = (b.acct dst).splCloseAuthOpt ∧
    (∀ k : Nat, 165 ≤ k → k < (b.acct dst).data.size → byteArrayRead a'.data k = byteArrayRead (b.acct dst).data k)
/-- The classic exact transfer theorem embeds without changing its public interface. -/
theorem SplPostGen.toCollateralPostGen
    {b : Slots c metas signers ix pid} {src dst mint : Fin 7} {amount : UInt64} {post : SvmState}
    (h : SplPostGen b src dst mint amount post) :
    CollateralPostGen splTokenProgId b src dst mint amount post :=
  have hs := h.srcSize
  have hd := h.dstSize
  ⟨by simpa only [CollateralTransferFootprint, ite_eq_right (by decide : splTokenProgId ≠ splToken2022ProgId)]
    using h.frame, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, h.srcOwner, h.dstOwner, h.srcMintPre, h.dstMintPre,
    let ⟨a, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.srcCommit
    ⟨a, h0, h1, h2.trans hs.symm, h3, h4, h5, h6, h7, h8, h9, h10, fun _ _ _ => by omega⟩,
    let ⟨a, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.dstCommit
    ⟨a, h0, h1, h2.trans hd.symm, h3, h4, h5, h6, h7, h8, h9, h10, fun _ _ _ => by omega⟩⟩
/-- Caller readback for a Token-2022 account (165B base OR 170B `ImmutableOwner` ATA, `< 178` bytes).
    The balance is read from the callee snapshot, without assuming a debit or credit equation. -/
structure Token2022AccountReadback (b : Slots c metas signers ix pid) (i mint : Fin 7)
    (mem mem' : UInt64 → UInt8) (info : CpiAccountInfo) (post : SvmState) : Prop where
  size : 165 ≤ (b.acct i).data.size ∧ (b.acct i).data.size < 178
  owner : (b.acct i).owner = splToken2022ProgId
  mintPre : (b.acct i).splMint = b.key mint
  amountPre : memReadU64 mem (info.dataPtr + 64) = (b.acct i).splAmount
  committed : ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
    a'.owner = (b.acct i).owner ∧ a'.data.size = (b.acct i).data.size ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct i).splOwner ∧ a'.splState = 1 ∧
    ((b.acct i).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    a'.splAmount = memReadU64 mem' (info.dataPtr + 64) ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 ∧
    a'.splCloseAuthOpt = (b.acct i).splCloseAuthOpt ∧
    (∀ k : Nat, 165 ≤ k → k < (b.acct i).data.size → byteArrayRead a'.data k = byteArrayRead (b.acct i).data k)
/-- An actual CPI syscall and its decoded Token-2022 call, parameterized by the pre-transfer dirty slot set. -/
structure Token2022TransferRunDirty (dirty : List (Fin 7)) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
    before.slot before.epochStartTimestamp before.epoch before.leaderScheduleEpoch
    before.unixTimestamp before.rent before.callerSlotOrigDataLens
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  distinct : Token2022Cpi.selfTransfer before.mem srcInfo dstInfo = false
  dstDataLen : dstInfo.dataLen.toNat < 178
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (TxCommitFrame.dirtyData b dirty x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
/-- Standard `[0, 1]` dirty-slot Token-2022 transfer run. -/
abbrev Token2022TransferRun (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) :=
  Token2022TransferRunDirty [0, 1] b src dst mint amount h post
/-- Source account readback projection on `Token2022TransferRun`. -/
theorem Token2022TransferRun.source {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {h : VerifyCpiHandler} {post : SvmState}
    (run : Token2022TransferRun b src dst mint amount h post) :
    Token2022AccountReadback b src mint run.before.mem run.propMem run.srcInfo post :=
  Token2022TransferRunDirty.source run
/-- Destination account readback projection on `Token2022TransferRun`. -/
theorem Token2022TransferRun.destination {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {h : VerifyCpiHandler} {post : SvmState}
    (run : Token2022TransferRun b src dst mint amount h post) :
    Token2022AccountReadback b dst mint run.before.mem run.propMem run.dstInfo post :=
  Token2022TransferRunDirty.destination run
/-- Outer caller memory frame projection on `Token2022TransferRun`. -/
theorem Token2022TransferRun.frame {b : Slots c metas signers ix pid} {src dst mint : Fin 7}
    {amount : UInt64} {h : VerifyCpiHandler} {post : SvmState}
    (run : Token2022TransferRun b src dst mint amount h post) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ (TxCommitFrame.dirtyData b [0, 1] x ∨
        CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
      post.mem x = b.sPre.mem x :=
  Token2022TransferRunDirty.frame run
/-- Any Token-2022 destination account shorter than 178 bytes (including 165B base accounts and
    170B mainnet `ImmutableOwner` ATAs) cannot hold an 8-byte `TransferFeeAmount` extension. -/
theorem transferFeeAmountOffOpt_none_of_len_lt_178 (mem : UInt64 → UInt8) {dst : CpiAccountInfo}
    (hLen : dst.dataLen.toNat < 178) : Token2022Cpi.transferFeeAmountOffOpt mem dst = none := by
  unfold Token2022Cpi.transferFeeAmountOffOpt
  cases LeanSVM.Token2022.findExtensionOffset dst.dataPtr dst.dataLen
      LeanSVM.Token2022.ExtensionType.TransferFeeAmount { mem := mem } with
  | err _ _ => rfl
  | ok off _ =>
    dsimp only
    split
    next hC =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
      have h170 : (170 : UInt64).toNat = 170 := rfl
      have hle := UInt64.le_iff_toNat_le.mp hC.1.2
      omega
    next => rfl
theorem transferFeeAmountOffOpt_none_of_len165 (mem : UInt64 → UInt8) {dst : CpiAccountInfo}
    (hLen : dst.dataLen = 165) : Token2022Cpi.transferFeeAmountOffOpt mem dst = none :=
  transferFeeAmountOffOpt_none_of_len_lt_178 mem (hLen ▸ by decide)
theorem transferFeeAmountOffOpt_none_of_len170 (mem : UInt64 → UInt8) {dst : CpiAccountInfo}
    (hLen : dst.dataLen = 170) : Token2022Cpi.transferFeeAmountOffOpt mem dst = none :=
  transferFeeAmountOffOpt_none_of_len_lt_178 mem (hLen ▸ by decide)
private theorem transferFee_zero_of_checks {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo}
    (hChk : Token2022Cpi.transferChecks mem inv src mint dst auth = true)
    (hNSelf : Token2022Cpi.selfTransfer mem src dst = false)
    (hNoDst : Token2022Cpi.transferFeeAmountOffOpt mem dst = none) :
    Token2022Cpi.transferFee mem inv mint (memReadU64 mem (inv.dataPtr + 1)) = 0 := by
  unfold Token2022Cpi.transferChecks at hChk
  simp only [Bool.and_eq_true] at hChk
  have hTail := hChk.2
  unfold Token2022Cpi.transferFee
  cases hOpt : Token2022Cpi.transferFeeOpt mem inv mint (memReadU64 mem (inv.dataPtr + 1)) with
  | none =>
    rw [hOpt] at hTail
    cases hTail
  | some fee =>
    rw [hOpt] at hTail
    dsimp only at hTail
    rw [Bool.and_eq_true] at hTail
    have hFeeDst := hTail.1
    rw [hNSelf, Bool.false_or, hNoDst] at hFeeDst
    cases hZ : (fee == 0)
    · rw [hZ] at hFeeDst
      cases hFeeDst
    · exact beq_iff_eq.mp hZ
/-- Exact committed accounting follows from the Token-2022 policy and `token2022_transferChecked_exact_delta`,
    covering BOTH 165B base accounts and 170B mainnet `ImmutableOwner` ATAs (preserving TLV bytes `165..len-1`). -/
theorem transferChecked_token2022_commit
    {hCpi : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64) (post : SvmState)
    (run : Token2022TransferRun b src dst mint amount hCpi post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  have hOk := cpiPolicyAgaveToken2022_agree hp _ _ _ run.token2022 run.call
  obtain ⟨source, mintInfo, dest, auth, infos, checks, _, _, _, _, _, _⟩ :=
    token2022_transferChecked_effect run.token2022 run.opcode hOk
  cases run.infos.symm.trans infos
  have hNoDst := transferFeeAmountOffOpt_none_of_len_lt_178 run.before.mem run.dstDataLen
  have hFee0 := transferFee_zero_of_checks checks run.distinct hNoDst
  obtain ⟨_, _, funded, room, debit, credit, _, _, _⟩ :=
    token2022_transferChecked_exact_delta run.token2022 run.opcode run.infos run.distinct hFee0 hOk
  rw [run.amountEncoded, run.source.amountPre] at funded debit
  rw [run.amountEncoded, run.destination.amountPre] at room credit
  obtain ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, balanceA, magicA, closeA, tlvA⟩ :=
    run.source.committed
  obtain ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, _, balanceD, magicD, closeD, tlvD⟩ :=
    run.destination.committed
  exact ⟨run.frame, run.source.size, run.destination.size, run.source.owner, run.destination.owner,
    run.source.mintPre, run.destination.mintPre,
    ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, funded, UInt64.toNat_inj.mp (by
      rw [balanceA, debit, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr funded)]), magicA, closeA, tlvA⟩,
    ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, run.destinationDelegate d foundD,
      room, UInt64.toNat_inj.mp (by rw [balanceD, credit, u64_add_toNat_noWrap room]), magicD, closeD, tlvD⟩⟩
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
