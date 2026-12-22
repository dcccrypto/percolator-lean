import LeanSVM.Verify.ExitViewAuto
/-
  `#200` G3: compiled forward existence of a flat collateral withdrawal (Core Op 7 `WithdrawCollateral`), over
  any chain and `LocalTxSetup`. Every premise is a fact about the account database, the instruction bytes, the
  meta list or the signer list (`FlatReady`). No premise mentions an `SvmState` or a stack pointer.
    1. `withdrawMetas`, `FlatReady`: the seven accounts and the account-database facts of the withdrawal.
    2. `ledger`: the margin guards and readbacks of the three ledger debits (`capital`, `totalCapital`,
       `vaultBalance`) at any state that is stack-only after the serialized one.
    3. `fwd_freshLoop`: forward rule of `checkAllLegsFreshLoop` over eight inactive leg slots.
    4. `cpi_at`: the vault-signed `TransferChecked` (authority = source) after the ledger writes.
    5. `withdraw_runs`: `handleWithdrawCollateral` executes with its footprint inside the four dirty slots.
    6. `op7_flat_withdraw_exists`: `Core.dispatch` commits an `ExitStep`. The portfolio `capital` and the `Dex`
       `totalCapital` and `vaultBalance` drop by `amt`, the vault token account pays exactly `amt` to the
       destination token account, and every key outside `[dex, pfl, destTok, vault]` keeps its account.
    7. `op7_flat_withdraw_witness`: the theorem instantiated on the concrete `wChain`.
  Scope. Seven accounts with no trailing market accounts, so "flat" is `active = 0` in all eight leg slots.
  Classic SPL Token only (the Token-2022 arm is not covered). Besides `0 < amt ≤ capital`, the handler's margin
  guard `totalIm ≤ capital - amt + totalLockedMm` (wrapping `UInt64` arithmetic, as compiled) and
  `amt ≤ vaultBalance`, the handler also needs `amt ≤ totalCapital` and `capital - amt + totalLockedMm < 2^64`.
  Nothing here proves that `destTok` is owned by `owner`: the handler does not check it. Only the five listed
  words are pinned. The other bytes of the four dirty accounts are not described.
-/
import LeanSVM.Verify.ConstructivePdaTransferAuto
import LeanSVM.Verify.SplExitAuto
import Percolator.Verify.PromiseCoreWindDownFwd

namespace Percolator.Verify.PromiseCoreFlatWithdrawFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify MathSpecs TxForward TxCommitFrame WireAuto.CpiBufAuto
open ConstructiveAuto ConstructiveChainAuto ConstructiveExitAuto ConstructivePdaTransferAuto
open LeanSVM.Verify.SplExitAuto Percolator.Verify.PromiseCoreWindDownCranksFwd
open Percolator.Core.Kernels Percolator.Core.VaultOps


/-- Accounts of `WithdrawCollateral` in handler order, with no trailing market accounts. -/
def withdrawMetas (dex pfl owner destTok mint vault : Pubkey) : List TxAccMeta :=
  [⟨dex, true⟩, ⟨pfl, true⟩, ⟨owner, false⟩, ⟨destTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩, ⟨splTokenProgId, false⟩]

/-- Database facts of a flat portfolio that can withdraw `amt`. -/
structure FlatReady (pid dex owner mint vault : Pubkey) (dexA pflA vaultA mintA destA : ChainAcct) (amt : UInt64)
    (dec bump : UInt8) : Prop where
  dexOwner : dexA.owner = pid
  dexSize : dexA.data.size = Dex.size.toNat
  dexMagic : (Dex.readBytes dexA.data).magic = MAGIC_DEX
  dexMint : (Dex.readBytes dexA.data).quoteMint = mint
  dexVault : (Dex.readBytes dexA.data).vaultPda = vault
  dexDec : (Dex.readBytes dexA.data).decimals = dec
  dexBump : (Dex.readBytes dexA.data).vaultBump = bump
  backed : amt ≤ (Dex.readBytes dexA.data).vaultBalance
  booked : amt ≤ (Dex.readBytes dexA.data).totalCapital
  pflOwner : pflA.owner = pid
  pflSize : pflA.data.size = PflOff.size.toNat
  pflMagic : (PortfolioHeader.readBytes pflA.data).magic = MAGIC_PORTFOLIO
  pflDex : (PortfolioHeader.readBytes pflA.data).dex = dex
  pflUser : (PortfolioHeader.readBytes pflA.data).owner = owner
  positive : 0 < amt
  funded : amt ≤ (PortfolioHeader.readBytes pflA.data).capital
  noWrap : ((PortfolioHeader.readBytes pflA.data).capital - amt).toNat +
    (PortfolioHeader.readBytes pflA.data).totalLockedMm.toNat < 2 ^ 64
  margin : (PortfolioHeader.readBytes pflA.data).totalIm ≤
    (PortfolioHeader.readBytes pflA.data).capital - amt + (PortfolioHeader.readBytes pflA.data).totalLockedMm
  idle : ∀ j < 8, (portfolioLayout.readSlotBytes pflA.data j).active = 0
  spl : SplTransferFacts vaultA mintA destA mint vault amt dec
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dex bump) (pubkeyToBytes pid) = pubkeyToBytes vault
  offCurve : ConcreteIsOffCurvePda vault

scoped macro "slot!" : term => `(by simp [withdrawMetas])
scoped notation "ptr" S:max k:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) k
scoped notation "dat" S:max k:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) k)
scoped notation "DW" =>
  ([⟨0, slot!⟩, ⟨1, slot!⟩, ⟨3, slot!⟩, ⟨5, slot!⟩] : List (Fin (List.length (withdrawMetas _ _ _ _ _ _))))

/-- Guards and readbacks of the three ledger debits, from a state that is stack-only after `s₀`. -/
theorem ledger {s₀ s : SvmState} {d p : Ptr} {y : UInt64} {D : Dex} {H : PortfolioHeader}
    (only : MemStackOr s₀ s (fun _ => False)) (md : inAccMem d Dex.size.toNat)
    (mp : inAccMem p PortfolioHeader.size.toNat) (dj : spansDisjoint d Dex.size p PortfolioHeader.size)
    (hD : Dex.read s₀ d = D) (hP : PortfolioHeader.read s₀ p = H) (cap : y.toNat ≤ H.capital.toNat)
    (nw : (H.capital - y).toNat + H.totalLockedMm.toNat < 2 ^ 64) (im : H.totalIm ≤ H.capital - y + H.totalLockedMm)
    (tc : y.toNat ≤ D.totalCapital.toNat) (vb : y.toNat ≤ D.vaultBalance.toNat) :
    let s3 := s.writeU64 (p + PortfolioHeader.capitalOff) (s.readU64 (p + PortfolioHeader.capitalOff) - y)
    let s4 := s3.writeU64 (d + Dex.totalCapitalOff) (s3.readU64 (d + Dex.totalCapitalOff) - y)
    let s5 := s4.writeU64 (d + Dex.vaultBalanceOff) (s4.readU64 (d + Dex.vaultBalanceOff) - y)
    y.toNat ≤ (s.readU64 (p + PortfolioHeader.capitalOff)).toNat ∧
    (s.readU64 (p + PortfolioHeader.capitalOff) - y).toNat +
      (s.readU64 (p + PortfolioHeader.totalLockedMmOff)).toNat < 2 ^ 64 ∧
    decide (s.readU64 (p + PortfolioHeader.capitalOff) - y + s.readU64 (p + PortfolioHeader.totalLockedMmOff) ≥
      s.readU64 (p + PortfolioHeader.totalImOff)) = true ∧
    y.toNat ≤ (s3.readU64 (d + Dex.totalCapitalOff)).toNat ∧ y.toNat ≤ (s4.readU64 (d + Dex.vaultBalanceOff)).toNat ∧
    s5.readU8 (d + Dex.decimalsOff) = D.decimals ∧ s5.readU8 (d + Dex.vaultBumpOff) = D.vaultBump ∧
    s5.readU64 (p + PortfolioHeader.capitalOff) = H.capital - y ∧
    s5.readU64 (d + Dex.totalCapitalOff) = D.totalCapital - y ∧
    s5.readU64 (d + Dex.vaultBalanceOff) = D.vaultBalance - y := by
  intro s3 s4 s5
  have D2 : Dex.read s d = D := (stackOnly_preserves_readStruct (svm_codec Dex) only md).trans hD
  have P2 : PortfolioHeader.read s p = H :=
    (stackOnly_preserves_readStruct (svm_codec PortfolioHeader) only mp).trans hP
  have bp (off : UInt64) (h : off.toNat + 8 ≤ PortfolioHeader.size.toNat) := (inAccMem_sub mp (off := off) h).2
  have bd (off : UInt64) (h : off.toNat + 8 ≤ Dex.size.toNat) := (inAccMem_sub md (off := off) h).2
  obtain ⟨P3, f3⟩ := PortfolioHeader.read_after_set_capital p _ s s3 mp
    (fwd_storeU64 p _ _ s (Nat.le_of_lt (bp _ (by decide)))).run
  have D3 := (Dex.read_eq_of_structMemWrites md mp (by decide) dj f3).trans D2
  have e4 : s3.readU64 (d + Dex.totalCapitalOff) = D.totalCapital := congrArg Dex.totalCapital D3
  have g4 : y.toNat ≤ (s3.readU64 (d + Dex.totalCapitalOff)).toNat := e4.symm ▸ tc
  obtain ⟨D4, -, -, -, f4⟩ := Dex.read_after_sub_totalCapital d y Err.arithmeticOverflow _ s3 s4 md
    (fwd_subU64AtErr d _ y _ s3 g4 (Nat.le_of_lt (bd _ (by decide)))).run
  have P4 := (PortfolioHeader.read_eq_of_structMemWrites mp md (by decide) dj.symm f4).trans P3
  rw [D3] at D4
  have e5 : s4.readU64 (d + Dex.vaultBalanceOff) = D.vaultBalance := congrArg Dex.vaultBalance D4
  have g5 : y.toNat ≤ (s4.readU64 (d + Dex.vaultBalanceOff)).toNat := e5.symm ▸ vb
  obtain ⟨D5, -, -, -, f5⟩ := Dex.read_after_sub_vaultBalance d y Err.arithmeticOverflow _ s4 s5 md
    (fwd_subU64AtErr d _ y _ s4 g5 (Nat.le_of_lt (bd _ (by decide)))).run
  have P5 := (PortfolioHeader.read_eq_of_structMemWrites mp md (by decide) dj.symm f5).trans P4
  rw [D4] at D5
  have e1 : s.readU64 (p + PortfolioHeader.capitalOff) = H.capital := congrArg PortfolioHeader.capital P2
  have e2 : s.readU64 (p + PortfolioHeader.totalLockedMmOff) = H.totalLockedMm :=
    congrArg PortfolioHeader.totalLockedMm P2
  have e3 : s.readU64 (p + PortfolioHeader.totalImOff) = H.totalIm := congrArg PortfolioHeader.totalIm P2
  have h6 := congrArg Dex.decimals D5
  have h7 := congrArg Dex.vaultBump D5
  dsimp only [Dex.read] at h6 h7
  rw [e1, e2, e3]
  exact ⟨cap, nw, decide_eq_true im, g4, g5, h6, h7,
    (congrArg PortfolioHeader.capital P5).trans (congrArg (· - y) e1), congrArg Dex.totalCapital D5,
    congrArg Dex.vaultBalance D5⟩

/-- The freshness loop passes over a portfolio whose eight leg slots are all inactive. -/
theorem freshLoop_idle (p fc cur idx : UInt64) (s : SvmState)
    (idle : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0) :
    checkAllLegsFreshLoop p fc cur idx true s = .ok () s := by
  rw [checkAllLegsFreshLoop]
  split
  · rfl
  · have h8 := Specs.lt8_of_not_ge ‹_›
    refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
    rw [show s.readU8 (legPtrAt p idx + Leg.activeOff) = 0 from idle idx (Nat.le_refl _) h8]
    exact freshLoop_idle p fc cur (idx + 1) s fun j hj hj8 => idle j (by grind [Specs.succ_toNat]) hj8
termination_by 8 - idx.toNat

/-- Every leg slot of the portfolio record at `p` is inactive in state `s`. -/
def LegsIdle (s : SvmState) (p : Ptr) : Prop := ∀ j : UInt64, j.toNat < 8 → (Leg.read s (legPtrAt p j)).active = 0

/-- Forward rule: the freshness loop is a no-op on eight inactive leg slots. -/
@[svm_fwd_rule] theorem fwd_freshLoop (p fc cur : UInt64) (s : SvmState) (idle : LegsIdle s p) :
    TxExecState (fun _ => False) (checkAllLegsFreshLoop p fc cur 0 true) s () s :=
  fwd_of_eq (freshLoop_idle p fc cur 0 s fun j _ => idle j)

variable {P : AgavePolicy} {c : Chain} {dex pfl owner destTok mint vault pid : Pubkey} {ix : ByteArray}
  {amt : UInt64} {dec bump : UInt8}

/-- The vault-signed payout succeeds at any state that differs from the serialized one by stack and ledger
    writes, and keeps the three ledger words. -/
theorem cpi_at (S : LocalTxSetup c (withdrawMetas dex pfl owner destTok mint vault) [owner] ix pid)
    (R : FlatReady pid dex owner mint vault (c.acctOrEmpty dex) (c.acctOrEmpty pfl)
      (c.acctOrEmpty vault) (c.acctOrEmpty mint) (c.acctOrEmpty destTok) amt dec bump)
    {s : SvmState} {a x₁ x₂ x₃ : UInt64} {d bp : UInt8}
    (frame : MemStackOr S.slots.sPre s (dirtyData S.slots [⟨0, slot!⟩, ⟨1, slot!⟩])) (plain : PlainStep S.slots.sPre s)
    (room : MathSpecs.StackRoom s 449) (ha : a = amt) (hd : d = dec) (hb : bp = bump)
    (r₁ : s.readU64 ((dat S 1) + PortfolioHeader.capitalOff) = x₁)
    (r₂ : s.readU64 ((dat S 0) + Dex.totalCapitalOff) = x₂) (r₃ : s.readU64 ((dat S 0) + Dex.vaultBalanceOff) = x₃) :
    TxExecution (dirtyData S.slots DW)
      (CPI.tokenTransferCheckedSigned (ptr S 6) (ptr S 5) (ptr S 4) (ptr S 3) (ptr S 5) a d TAG_DEX_VAULT
        (AccountView.keyPtr (ptr S 0)) bp) s
      (fun _ u => u.readU64 ((dat S 1) + PortfolioHeader.capitalOff) = x₁ ∧
        u.readU64 ((dat S 0) + Dex.totalCapitalOff) = x₂ ∧ u.readU64 ((dat S 0) + Dex.vaultBalanceOff) = x₃ ∧
        splBalance u (ptr S 5) = splBalance S.slots.sPre (ptr S 5) - amt ∧
        splBalance u (ptr S 3) = splBalance S.slots.sPre (ptr S 3) + amt) := by
  subst ha hd hb
  have I := pdaTransferInputs S (tok := ⟨6, slot!⟩) (src := ⟨5, slot!⟩) (mint := ⟨4, slot!⟩) (dst := ⟨3, slot!⟩)
    (auth := ⟨5, slot!⟩) (by simp) (S.metaWritable ⟨5, slot!⟩ rfl) (S.metaWritable ⟨3, slot!⟩ rfl) R.spl
  obtain ⟨m, sp', eq⟩ := plain
  have J := transferInputs_after S I R.spl.srcNonExec R.spl.dstNonExec eq frame (by simp)
  have seed : readPubkey s (AccountView.keyPtr (ptr S 0)) = dex :=
    ((S.slots.hdr_unchanged_of_inDirtyDataSlots frame (S.nonDup ⟨0, slot!⟩)).readPubkey
      (AccountHeaderTactic.bundle_hdr_spanValid S.slots (S.nonDup ⟨0, slot!⟩)) (off := ABI.accKeyOffset)
      (by decide)).symm.trans (S.facts 0 slot!).key
  have auth : accKey s (ptr S 5) = vault := key_after S frame (i := ⟨5, slot!⟩) (by simp)
  have caller : s.callerProgramId = pubkeyToBytes pid := congrArg SvmState.callerProgramId eq
  obtain ⟨⟨⟩, u, e, debit, credit⟩ := tokenTransferCheckedSigned_succeeds_general (tag := TAG_DEX_VAULT)
    (bump := bp) J room (inAccMem_iff_spanValid.mpr (S.facts 0 slot!).keySpan)
    (caller ▸ (rfl : (pubkeyToBytes pid).length = 32))
    (by rw [seed, caller, auth]
        exact R.pda) (auth.symm ▸ R.offCurve)
  have fs : 72 ≤ (S.slots.acct ⟨5, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.srcSize.symm)
  have fd : 72 ≤ (S.slots.acct ⟨3, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.dstSize.symm)
  have keep (k : Nat) (hk : k < (withdrawMetas dex pfl owner destTok mint vault).length) (n5 : k ≠ 5) (n3 : k ≠ 3)
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨k, hk⟩).data.size) :
      u.readU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) =
        s.readU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) :=
    have within := FrameAuto.slot_data_subspan (w := 8) (S.nonDup ⟨k, hk⟩) (Nat.le_trans fit (Nat.le_add_right _ _))
    FrameAuto.MemStackOr.readU64_disjoint (e.mem.weaken (S.transferWrites_dirty (src := ⟨5, slot!⟩)
      (dst := ⟨3, slot!⟩) (by simp) (by simp) fs fd)) (FrameAuto.slot_spanValid within (S.nonDup _))
      (Avoids.clean_slot (dirty := [⟨5, slot!⟩, ⟨3, slot!⟩]) within (S.nonDup _) (by simp [Fin.ext_iff, n5, n3]))
  refine ⟨(), u, e.weaken (S.transferWrites_dirty (src := ⟨5, slot!⟩) (dst := ⟨3, slot!⟩) (by simp) (by simp) fs
    fd), ?_⟩
  exact ⟨(keep 1 slot! (by decide) (by decide) _ (Nat.le_trans (by decide) (Nat.le_of_eq R.pflSize.symm))).trans r₁,
    (keep 0 slot! (by decide) (by decide) _ (Nat.le_trans (by decide) (Nat.le_of_eq R.dexSize.symm))).trans r₂,
    (keep 0 slot! (by decide) (by decide) _ (Nat.le_trans (by decide) (Nat.le_of_eq R.dexSize.symm))).trans r₃,
    debit.trans (congrArg (· - a) (readU64_after S frame (i := ⟨5, slot!⟩) (by simp) (by decide))),
    credit.trans (congrArg (· + a) (readU64_after S frame (i := ⟨3, slot!⟩) (by simp) (by decide)))⟩

local notation "M" => withdrawMetas dex pfl owner destTok mint vault
local notation:max "Ready" c:max => FlatReady pid dex owner mint vault (Chain.acctOrEmpty c dex)
  (Chain.acctOrEmpty c pfl) (Chain.acctOrEmpty c vault) (Chain.acctOrEmpty c mint) (Chain.acctOrEmpty c destTok)

/-- The handler runs: all checks pass, the three ledger words are debited and the vault pays `amt`. -/
theorem withdraw_runs (S : LocalTxSetup c M [owner] ix pid) (R : Ready c amt dec bump)
    (len : 9 ≤ ix.size) (full : byteArrayReadU64 ix 1 = amt) :
    TxExecution (dirtyData S.slots DW) (handleWithdrawCollateral ACC_MEM_LO) S.slots.sPre (fun _ u =>
      u.readU64 ((dat S 1) + PortfolioHeader.capitalOff) =
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital - amt ∧
      u.readU64 ((dat S 0) + Dex.totalCapitalOff) = (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital - amt ∧
      u.readU64 ((dat S 0) + Dex.vaultBalanceOff) = (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - amt ∧
      splBalance u (ptr S 5) = splBalance S.slots.sPre (ptr S 5) - amt ∧
      splBalance u (ptr S 3) = splBalance S.slots.sPre (ptr S 3) + amt) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := And.intro (S.facts 0 slot!) (And.intro (S.facts 1 slot!) (And.intro
    (S.facts 2 slot!) (And.intro (S.facts 3 slot!) (And.intro (S.facts 4 slot!) (And.intro (S.facts 5 slot!)
    (S.facts 6 slot!))))))
  have z0 : Dex.size.toNat ≤ (S.slots.acct ⟨0, slot!⟩).data.size := Nat.le_of_eq R.dexSize.symm
  have z1 : PflOff.size.toNat ≤ (S.slots.acct ⟨1, slot!⟩).data.size := Nat.le_of_eq R.pflSize.symm
  have hp := fwd_parseStrict7Trail S.slots PErr.aliasedAccounts (Nat.le_refl 7) fun j _ => S.nonDup j
  have len9 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len))
  have word : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = amt := (S.ixWord 1 len).trans full
  have sg := f2.signer_ne (List.mem_singleton_self _)
  have w0 := f0.writable_ne (S.metaWritable ⟨0, slot!⟩ rfl)
  have w1 := f1.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl)
  have ow0 := f0.owned R.dexOwner
  have ow1 := f1.owned R.pflOwner
  have dl0 : S.slots.sPre.readU64 ((ptr S 0) + ABI.accDataLenOffset) = Dex.size :=
    f0.dataLen.trans (by rw [show (S.slots.acct ⟨0, slot!⟩).data.size = _ from R.dexSize, UInt64.ofNat_toNat])
  have dl1 : S.slots.sPre.readU64 ((ptr S 1) + ABI.accDataLenOffset) = PortfolioHeader.size + MAX_LEGS * Leg.size :=
    f1.dataLen.trans (by rw [show (S.slots.acct ⟨1, slot!⟩).data.size = _ from R.pflSize, UInt64.ofNat_toNat]
                         decide)
  have rd : Dex.read S.slots.sPre (dat S 0) = Dex.readBytes (c.acctOrEmpty dex).data :=
    f0.readStruct (svm_codec Dex) z0
  have rp : PortfolioHeader.read S.slots.sPre (dat S 1) = PortfolioHeader.readBytes (c.acctOrEmpty pfl).data :=
    f1.readStruct (svm_codec PortfolioHeader) (Nat.le_trans (by decide) z1)
  have mg0 : S.slots.sPre.readU32 (dat S 0) = MAGIC_DEX := (congrArg Dex.magic rd).trans R.dexMagic
  have mg1 : S.slots.sPre.readU32 (dat S 1) = MAGIC_PORTFOLIO := (congrArg _ (u64_add_0 _)).symm.trans
    (((congrArg PortfolioHeader.magic rp).trans R.pflMagic : S.slots.sPre.readU32 ((dat S 1) + 0) = _))
  have kd : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) =
      readPubkey S.slots.sPre ((dat S 1) + PortfolioHeader.dexOff) :=
    f0.key.trans ((congrArg PortfolioHeader.dex rp).trans R.pflDex).symm
  have ko : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) =
      readPubkey S.slots.sPre ((dat S 1) + PortfolioHeader.ownerOff) :=
    f2.key.trans ((congrArg PortfolioHeader.owner rp).trans R.pflUser).symm
  have n4 : (S.slots.sPre.readU8 (ptr S 4) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f4.marker
  have n5 : (S.slots.sPre.readU8 (ptr S 5) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f5.marker
  have n6 : (S.slots.sPre.readU8 (ptr S 6) == ABI.nonDupMarker) = true := beq_iff_eq.mpr f6.marker
  have tk : TxExecState (fun _ => False) (checkTokenProg (ptr S 6)) S.slots.sPre () S.slots.sPre :=
    fwd_of_eq ((Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff ..).mpr ⟨rfl, .inl f6.key⟩)
  have km : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 4)) =
      readPubkey S.slots.sPre ((dat S 0) + Dex.quoteMintOff) :=
    f4.key.trans ((congrArg Dex.quoteMint rd).trans R.dexMint).symm
  have kv : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 5)) =
      readPubkey S.slots.sPre ((dat S 0) + Dex.vaultPdaOff) :=
    f5.key.trans ((congrArg Dex.vaultPda rd).trans R.dexVault).symm
  have om : readPubkey S.slots.sPre (AccountView.ownerPtr (ptr S 4)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 6)) := (f4.owner.trans R.spl.mintOwner).trans f6.key.symm
  have ov : readPubkey S.slots.sPre (AccountView.ownerPtr (ptr S 5)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 6)) := (f5.owner.trans R.spl.srcOwner).trans f6.key.symm
  have kn : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 3)) ≠
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 5)) := fun h =>
    S.key_ne (i := ⟨3, slot!⟩) (j := ⟨5, slot!⟩) (by simp) ((f3.key.symm.trans h).trans f5.key)
  have am : decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) > 0) = true :=
    decide_eq_true (word.symm ▸ R.positive)
  obtain ⟨t, clock, ⟨m₀, sp₀, rfl⟩, stack, sp⟩ := getClockSlot_plain S.slots.sPre (S.room (by decide))
    (stack_aligned S)
  have clk : TxExecState (fun _ => False) Core.Kernels.getClockSlot S.slots.sPre S.slots.sPre.slot _ :=
    ⟨(AbstractVaultSpecs.kernel_getClock_iff ..).mpr clock, stack, by omega, rfl, rfl, rfl⟩
  -- `STACK_MEM_HI = 12884901888`. The clock buffer and the `FreshCtx` record take 40 bytes each.
  have spN : sp₀.toNat = 12884901848 := sp
  have room : StackRoom { S.slots.sPre with mem := m₀, stackSp := sp₀ }
      (FreshCtx.size + 7 &&& 18446744073709551608).toNat := ⟨spN ▸ by decide, spN ▸ by decide⟩
  obtain ⟨fc, hfc, alloc⟩ : ∃ fc : UInt64, fc.toNat = 12884901808 ∧
      TxExecState (fun _ => False) (stackAlloc FreshCtx.size) { S.slots.sPre with mem := m₀, stackSp := sp₀ } fc
        { S.slots.sPre with mem := m₀, stackSp := fc } :=
    ⟨_, (u64_sub_toNat_noWrap room.1).trans (congrArg (· - 40) spN), fwd_stackAlloc _ _ room⟩
  have b (off : UInt64) (h : off.toNat ≤ 32) : (fc + off).toNat + 8 ≤ 12884901888 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have st (off v : UInt64) (s : SvmState) (ho : off.toNat ≤ 32) :
      TxExecState (fun _ => False) (storeU64 fc off v) s () (s.writeU64 (fc + off) v) :=
    have h := fwd_storeU64 fc off v s (Nat.le_trans (b off ho) (by decide))
    ⟨h.run, stackOnly_of_span_below h.mem (b off ho), h.spGe, h.slotEq, h.clockUnixTs, h.clockEpoch⟩
  have wr {s u : SvmState} (h : MemStackOr s u (fun _ => False)) (off v : UInt64) (ho : off.toNat ≤ 32) :=
    h.trans_same (st off v u ho).mem
  have m0 : inAccMem (dat S 0) Dex.size.toNat := inAccMem_iff_spanValid.mpr (f0.spanValid z0)
  have m1 : inAccMem (dat S 1) PortfolioHeader.size.toNat :=
    inAccMem_iff_spanValid.mpr (f1.spanValid (Nat.le_trans (by decide) z1))
  have legs : ∀ j : UInt64, j.toNat < 8 → inAccMem (legPtrAt (dat S 1) j) Leg.size.toNat ∧
      (Leg.read S.slots.sPre (legPtrAt (dat S 1) j)).active = 0 := fun j h8 => by
    have e := (portfolioLayout.readBytes_pre S.slots (i := ⟨1, slot!⟩) rfl z1).2.1 j.toNat h8
    rw [UInt64.ofNat_toNat] at e
    exact ⟨inAccMem_iff_spanValid.mpr (portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid
      (f1.spanValid z1)) h8), (congrArg Leg.active e.symm).trans (R.idle j.toNat h8)⟩
  have dj : spansDisjoint (dat S 0) Dex.size (dat S 1) PortfolioHeader.size := by
    simpa only [u64_add_0] using S.dataDisjoint (i := ⟨0, slot!⟩) (j := ⟨1, slot!⟩) (oi := 0) (oj := 0)
      (by simp) (Nat.le_trans z0 (Nat.le_add_right _ _)) (Nat.le_trans (Nat.le_trans (by decide) z1)
      (Nat.le_add_right _ _))
  have le := UInt64.le_iff_toNat_le.mp R.funded
  have nw := R.noWrap
  have leT := UInt64.le_iff_toNat_le.mp R.booked
  have leV := UInt64.le_iff_toNat_le.mp R.backed
  have mg := R.margin
  rw [← word] at le nw mg leT leV
  have fit1 : PortfolioHeader.capitalOff.toNat + 8 ≤ (S.slots.acct ⟨1, slot!⟩).data.size :=
    Nat.le_trans (by decide) z1
  have fitT : Dex.totalCapitalOff.toNat + 8 ≤ (S.slots.acct ⟨0, slot!⟩).data.size := Nat.le_trans (by decide) z0
  have fitV : Dex.vaultBalanceOff.toNat + 8 ≤ (S.slots.acct ⟨0, slot!⟩).data.size := Nat.le_trans (by decide) z0
  have own {dirty : List (Fin (M).length)} (k : Nat) (hk : k < (M).length) (hd : ⟨k, hk⟩ ∈ dirty) (off : UInt64)
      (fit : off.toNat + 8 ≤ (S.slots.acct ⟨k, hk⟩).data.size) (x : Ptr)
      (hx : inSpan (AccountView.dataPtr (S.slots.slotPtr k) + off) 8 x) : dirtyData S.slots dirty x :=
    WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨k, hk⟩) hd rfl (off := off) (w := 8)
      (Nat.le_trans fit (Nat.le_add_right _ _)) hx
  have wc (v : UInt64) (s : SvmState) : TxExecState (dirtyData S.slots DW)
      (storeU64 (dat S 1) PortfolioHeader.capitalOff v) s () (s.writeU64 ((dat S 1) + PortfolioHeader.capitalOff) v) :=
    (fwd_storeU64 _ _ v s (f1.field fit1).2.1).weaken (own 1 slot! (by simp) _ fit1)
  have ws (off delta err : UInt64) (s : SvmState) (ho : off.toNat + 8 ≤ Dex.size.toNat)
      (h : delta.toNat ≤ (s.readU64 ((dat S 0) + off)).toNat) : TxExecState (dirtyData S.slots DW)
      (subU64At (dat S 0) off delta err) s (s.readU64 ((dat S 0) + off) - delta)
      (s.writeU64 ((dat S 0) + off) (s.readU64 ((dat S 0) + off) - delta)) :=
    (fwd_subU64AtErr _ off delta err s h (f0.field (Nat.le_trans ho z0)).2.1).weaken
      (own 0 slot! (by simp) off (Nat.le_trans ho z0))
  have dw (k : Nat) (hk : k < (M).length) (hd : (⟨k, hk⟩ : Fin (M).length) ∈ [⟨0, slot!⟩, ⟨1, slot!⟩])
      (off : UInt64) (fit : off.toNat + 8 ≤ (S.slots.acct ⟨k, hk⟩).data.size) (v : UInt64) {u : SvmState}
      (h : MemStackOr S.slots.sPre u (dirtyData S.slots [⟨0, slot!⟩, ⟨1, slot!⟩])) :
      MemStackOr S.slots.sPre (u.writeU64 (AccountView.dataPtr (S.slots.slotPtr k) + off) v)
        (dirtyData S.slots [⟨0, slot!⟩, ⟨1, slot!⟩]) :=
    h.trans_same ((memStackOr_writeU64 v ((S.facts k hk).field fit).2.1).weaken (own k hk hd off fit))
  have d1 := dw 1 slot! (by simp) _ fit1
  have d2 := dw 0 slot! (by simp) _ fitT
  have d3 := dw 0 slot! (by simp) _ fitV
  have wt (v : UInt64) (s : SvmState) :
      storeU64 (dat S 0) Dex.totalCapitalOff v s = .ok () (s.writeU64 ((dat S 0) + Dex.totalCapitalOff) v) :=
    (fwd_storeU64 _ _ v s (f0.field fitT).2.1).run
  have wv (v : UInt64) (s : SvmState) :
      storeU64 (dat S 0) Dex.vaultBalanceOff v s = .ok () (s.writeU64 ((dat S 0) + Dex.vaultBalanceOff) v) :=
    (fwd_storeU64 _ _ v s (f0.field fitV).2.1).run
  have pay := @cpi_at c dex pfl owner destTok mint vault pid ix amt dec bump S R
  have dcE := R.dexDec
  have bpE := R.dexBump
  have hS0 : S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.capitalOff) =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital := congrArg PortfolioHeader.capital rp
  have hLk0 : S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.totalLockedMmOff) =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm := congrArg PortfolioHeader.totalLockedMm rp
  have hIm0 : S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.totalImOff) =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm := congrArg PortfolioHeader.totalIm rp
  have hTc0 : S.slots.sPre.readU64 ((dat S 0) + Dex.totalCapitalOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital := congrArg Dex.totalCapital rd
  have hVb0 : S.slots.sPre.readU64 ((dat S 0) + Dex.vaultBalanceOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance := congrArg Dex.vaultBalance rd
  have hDec0 : S.slots.sPre.readU8 ((dat S 0) + Dex.decimalsOff) = dec := by
    have h6 := (congrArg Dex.decimals rd).trans dcE
    dsimp only [Dex.read] at h6
    exact h6
  have hBump0 : S.slots.sPre.readU8 ((dat S 0) + Dex.vaultBumpOff) = bump := by
    have h7 := (congrArg Dex.vaultBump rd).trans bpE
    dsimp only [Dex.read] at h7
    exact h7
  have hPflSz1 : S.slots.sPre.readU64 ((ptr S 1) + ABI.accDataLenOffset) = PflOff.size :=
    dl1.trans (by decide)
  have only := wr (wr (wr (wr (wr (stack.trans_same alloc.mem) FreshCtx.progIdOff S.slots.progIdPtr (by decide))
    FreshCtx.mktArrOff 0 (by decide)) FreshCtx.nArrOff 0 (by decide)) FreshCtx.trailStartOff
    (if UInt64.ofNat ((M).length - 7) > 0 then S.slots.slotPtr 7 else 0) (by decide)) FreshCtx.trailCntOff
    (UInt64.ofNat ((M).length - 7)) (by decide)
  have idle : LegsIdle _ (dat S 1) := fun j h8 =>
    (congrArg Leg.active (stackOnly_preserves_readStruct (svm_codec Leg) only (legs j h8).1)).trans (legs j h8).2
  obtain ⟨g1, g2, g3, g4, g5, e6, e7, r1, r2, r3⟩ := ledger only m0 m1 dj rd rp le nw mg leT leV
  let sClk := (((((({ S.slots.sPre with mem := m₀, stackSp := fc }).writeU64 (fc + FreshCtx.progIdOff) S.slots.progIdPtr
    ).writeU64 (fc + FreshCtx.mktArrOff) 0).writeU64 (fc + FreshCtx.nArrOff) 0).writeU64
      (fc + FreshCtx.trailStartOff) (if UInt64.ofNat ((M).length - 7) > 0 then S.slots.slotPtr 7 else 0)).writeU64
        (fc + FreshCtx.trailCntOff) (UInt64.ofNat ((M).length - 7)))
  have hP2 := stackOnly_preserves_readStruct (svm_codec PortfolioHeader) only m1 |>.trans rp
  have hD2 := stackOnly_preserves_readStruct (svm_codec Dex) only m0 |>.trans rd
  have hCapC : sClk.readU64 ((dat S 1) + PortfolioHeader.capitalOff) =
      (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital := congrArg PortfolioHeader.capital hP2
  have hTcC : sClk.readU64 ((dat S 0) + Dex.totalCapitalOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital := congrArg Dex.totalCapital hD2
  have hVbC : sClk.readU64 ((dat S 0) + Dex.vaultBalanceOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance := congrArg Dex.vaultBalance hD2
  let sMid1 := sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff)
    (sClk.readU64 ((dat S 1) + PortfolioHeader.capitalOff) -
      S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1))
  let sMid2 := sMid1.writeU64 ((dat S 0) + Dex.totalCapitalOff)
    (sMid1.readU64 ((dat S 0) + Dex.totalCapitalOff) -
      S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1))
  let sMid3 := sMid2.writeU64 ((dat S 0) + Dex.vaultBalanceOff)
    (sMid2.readU64 ((dat S 0) + Dex.vaultBalanceOff) -
      S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1))
  have hMid1Eq : sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff)
      (S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.capitalOff) - amt) = sMid1 := by
    simp only [sMid1, word, hS0, hCapC]
  have hTcAfter1 : sMid1.readU64 ((dat S 0) + Dex.totalCapitalOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital := by
    obtain ⟨_, f3⟩ := PortfolioHeader.read_after_set_capital (dat S 1) _ sClk sMid1 m1
      (fwd_storeU64 (dat S 1) _ _ sClk (f1.field fit1).2.1).run
    exact congrArg Dex.totalCapital ((Dex.read_eq_of_structMemWrites m0 m1 (by decide) dj f3).trans hD2)
  have hMid2Eq :
      (sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff)
        (S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.capitalOff) - amt)).writeU64
        ((dat S 0) + Dex.totalCapitalOff)
        (S.slots.sPre.readU64 ((dat S 0) + Dex.totalCapitalOff) - amt) = sMid2 := by
    simp only [sMid2, hMid1Eq, word, hTc0, hTcAfter1]
  have hVbAfter2 : sMid2.readU64 ((dat S 0) + Dex.vaultBalanceOff) =
      (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance := by
    obtain ⟨_, f3⟩ := PortfolioHeader.read_after_set_capital (dat S 1) _ sClk sMid1 m1
      (fwd_storeU64 (dat S 1) _ _ sClk (f1.field fit1).2.1).run
    have hD3 := (Dex.read_eq_of_structMemWrites m0 m1 (by decide) dj f3).trans hD2
    obtain ⟨hD4, _⟩ := Dex.read_after_set_totalCapital (dat S 0) _ sMid1 sMid2 m0
      (fwd_storeU64 (dat S 0) _ _ sMid1 (f0.field fitT).2.1).run
    rw [hD3] at hD4
    exact congrArg Dex.vaultBalance hD4
  have hMid3Eq :
      ((sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff)
        (S.slots.sPre.readU64 ((dat S 1) + PortfolioHeader.capitalOff) - amt)).writeU64
        ((dat S 0) + Dex.totalCapitalOff)
        (S.slots.sPre.readU64 ((dat S 0) + Dex.totalCapitalOff) - amt)).writeU64
        ((dat S 0) + Dex.vaultBalanceOff)
        (S.slots.sPre.readU64 ((dat S 0) + Dex.vaultBalanceOff) - amt) = sMid3 := by
    simp only [sMid3, hMid2Eq, word, hVb0, hVbAfter2]
  have room5 : 449 ≤ fc.toNat ∧ fc.toNat ≤ STACK_MEM_HI.toNat := ⟨hfc ▸ by decide, hfc ▸ by decide⟩
  have cpi := pay (d3 _ (d2 _ (d1 _ (stackOnly_weaken _ only)))) ⟨_, _, rfl⟩ room5 rfl rfl rfl
    (r1.trans (congrArg _ word)) (r2.trans (congrArg _ word)) (r3.trans (congrArg _ word))
  obtain ⟨⟨⟩, u, hCpiExec, hPost⟩ := cpi
  have hStep : handleWithdrawCollateral ACC_MEM_LO S.slots.sPre =
      CPI.tokenTransferCheckedSigned (ptr S 6) (ptr S 5) (ptr S 4) (ptr S 3) (ptr S 5)
        amt dec TAG_DEX_VAULT (AccountView.keyPtr (ptr S 0)) bump sMid3 := by
    have bindOk : ∀ {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {a : α} {s s' : SvmState},
        m s = .ok a s' → (m >>= f) s = f a s' := fun hm => by
      simp only [Bind.bind, SolanaM.bind, hm]
    let rRead : Percolator.Core.Impl.WithdrawRead :=
      ⟨ amt
      , (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital
      , (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalLockedMm
      , (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).totalIm
      , (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital
      , (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance
      , dec
      , bump ⟩
    have hQBind : ∀ {α β}
        (q : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α)
        (f : α → LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 β) p,
        (q >>= f).run p = (q.run p >>= fun a => (f a).run p) :=
      fun _ _ _ => rfl
    have hQPure : ∀ {α} (a : α) p,
        (Pure.pure a : LeanSVM.Verify.Query Percolator.Core.Impl.WithdrawSlot 9 α).run p = Pure.pure a :=
      fun _ _ => rfl
    have hSg : AccountView.isSigner (ptr S 2) S.slots.sPre = .ok true S.slots.sPre := by
      unfold AccountView.isSigner
      refine (bindOk ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
      simp [Pure.pure, SolanaM.pure, sg]
    have hWr0 : AccountView.isWritable (ptr S 0) S.slots.sPre = .ok true S.slots.sPre := by
      unfold AccountView.isWritable
      refine (bindOk ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
      simp [Pure.pure, SolanaM.pure, w0]
    have hWr1 : AccountView.isWritable (ptr S 1) S.slots.sPre = .ok true S.slots.sPre := by
      unfold AccountView.isWritable
      refine (bindOk ((rawLoadU8_ok_iff ..).mpr ⟨rfl, rfl⟩)).trans ?_
      simp [Pure.pure, SolanaM.pure, w1]
    have hEq (p q : Ptr) (heq : readPubkey S.slots.sPre p = readPubkey S.slots.sPre q) :
        pubkeyEq p q S.slots.sPre = .ok true S.slots.sPre :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [heq], rfl⟩
    have hNe (p q : Ptr) (hne : readPubkey S.slots.sPre p ≠ readPubkey S.slots.sPre q) :
        pubkeyEq p q S.slots.sPre = .ok false S.slots.sPre :=
      (pubkeyEq_ok_iff ..).mpr ⟨by simp [hne], rfl⟩
    have hLenD : AccountView.dataLen (ptr S 0) S.slots.sPre = .ok Dex.size S.slots.sPre :=
      (rawLoadU64_ok_iff ..).mpr ⟨dl0.symm, rfl⟩
    have hLenP : AccountView.dataLen (ptr S 1) S.slots.sPre = .ok PflOff.size S.slots.sPre :=
      (rawLoadU64_ok_iff ..).mpr ⟨hPflSz1.symm, rfl⟩
    have hMgD : loadU32 (dat S 0) Dex.magicOff S.slots.sPre = .ok MAGIC_DEX S.slots.sPre :=
      (loadU32_ok_iff ..).mpr ⟨by simpa [Dex.magicOff, u64_add_0] using mg0.symm, rfl⟩
    have hMgP : loadU32 (dat S 1) PortfolioHeader.magicOff S.slots.sPre = .ok MAGIC_PORTFOLIO S.slots.sPre :=
      (loadU32_ok_iff ..).mpr ⟨by simpa [PortfolioHeader.magicOff, u64_add_0] using mg1.symm, rfl⟩
    have hReq (e : UInt64) : SolanaM.require true e S.slots.sPre = .ok () S.slots.sPre := rfl
    have hReq64 (a e : UInt64) : SolanaM.require (a == a) e S.slots.sPre = .ok () S.slots.sPre := by
      simp [SolanaM.require, SolanaM.pure]
    have hReq32 (a : UInt32) (e : UInt64) : SolanaM.require (a == a) e S.slots.sPre = .ok () S.slots.sPre := by
      simp [SolanaM.require, SolanaM.pure]
    have hReadRun : Percolator.Core.Impl.withdrawAction.read.run
        ⟨fun i => match i with
          | .dex => ptr S 0 | .pfl => ptr S 1 | .owner => ptr S 2
          | .dest => ptr S 3 | .mint => ptr S 4 | .vault => ptr S 5
          | .tok => ptr S 6,
         TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ S.slots.sPre =
        .ok rRead S.slots.sPre := by
      dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler]
      simp only [hQBind, hQPure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.signer,
        LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
        LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.arg, LeanSVM.Verify.Query.word,
        LeanSVM.Verify.Query.byte, LeanSVM.Verify.Query.Key.ptr, Percolator.Core.Impl.checkTokenProgQuery]
      refine (bindOk hSg).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk hWr0).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk hWr1).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hEq _ _ ow0)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk hLenD).trans ?_
      refine (bindOk (hReq64 _ _)).trans ?_
      refine (bindOk hMgD).trans ?_
      refine (bindOk (hReq32 _ _)).trans ?_
      refine (bindOk (hEq _ _ ow1)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk hLenP).trans ?_
      refine (bindOk (hReq64 _ _)).trans ?_
      refine (bindOk hMgP).trans ?_
      refine (bindOk (hReq32 _ _)).trans ?_
      refine (bindOk (hEq _ _ kd.symm)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hEq _ _ ko.symm)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk tk.run).trans ?_
      refine (bindOk (hEq _ _ km.symm)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hEq _ _ kv.symm)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hEq _ _ om)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hEq _ _ ov)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk (hNe _ _ kn)).trans ?_
      refine (bindOk (hReq _)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨word.symm, rfl⟩)).trans ?_
      refine (bindOk (by simp [SolanaM.require, R.positive, SolanaM.pure] :
        SolanaM.require (amt > 0) PErr.invalidParams S.slots.sPre = .ok () S.slots.sPre)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨hS0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨hLk0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨hIm0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨hTc0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU64_ok_iff ..).mpr ⟨hVb0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU8_ok_iff ..).mpr ⟨hDec0.symm, rfl⟩)).trans ?_
      refine (bindOk ((loadU8_ok_iff ..).mpr ⟨hBump0.symm, rfl⟩)).trans ?_
      rfl
    have hComp : (Percolator.Core.Impl.withdrawCompute rRead).run sClk =
        .ok (rRead.freeCap - amt, rRead.totCap - amt, rRead.vaultBal - amt) sClk := by
      rw [(Percolator.Core.Impl.withdrawCompute rRead).valid sClk]
      have hEv : (Percolator.Core.Impl.withdrawCompute rRead).eval =
          .ok (rRead.freeCap - amt, rRead.totCap - amt, rRead.vaultBal - amt) := by
        rw [AbstractVaultSpecs.withdrawCompute_eval_ok_iff]
        exact ⟨R.funded, R.noWrap, R.margin, R.booked, R.backed, rfl⟩
      rw [hEv]
      rfl
    have hAssoc : ∀ {α β γ} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ),
        ((m >>= f) >>= g) = (m >>= fun y => f y >>= g) := by
      intro α β γ m f g
      funext st
      dsimp only [Bind.bind, SolanaM.bind]
      cases m st
      all_goals rfl
    have hPure : ∀ {α β} (y : α) (f : α → SolanaM β), (Pure.pure y >>= f) = f y :=
      fun _ _ => rfl
    unfold handleWithdrawCollateral
    refine (bindOk hp.run).trans ?_
    unfold LeanSVM.Verify.Query.CpiUpdate2.run
    refine (bindOk (by simp [SolanaM.require, len9, SolanaM.pure] :
      SolanaM.require ((TxBuilderAuto.ixSlice S.slots).len >= 9) Err.invalidInstructionData S.slots.sPre =
        .ok () S.slots.sPre)).trans ?_
    refine (bindOk hReadRun).trans ?_
    dsimp only [Percolator.Core.Impl.withdrawAction, Percolator.Core.Impl.withdrawCollateralHandler,
      Percolator.Core.Impl.withdrawClock, LeanSVM.Writes.put, LeanSVM.Writes.nil,
      LeanSVM.Verify.VerifiedCpiHandler.splAfter, LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.after,
      LeanSVM.Verify.VerifiedCpiHandler.SplTransferCall.run, Percolator.Core.Impl.withdrawTransferCall]
    simp only [hAssoc, hPure]
    refine (bindOk clk.run).trans ?_
    refine (bindOk alloc.run).trans ?_
    refine (bindOk (st FreshCtx.progIdOff S.slots.progIdPtr _ (by decide)).run).trans ?_
    refine (bindOk (st FreshCtx.mktArrOff 0 _ (by decide)).run).trans ?_
    refine (bindOk (st FreshCtx.nArrOff 0 _ (by decide)).run).trans ?_
    refine (bindOk (st FreshCtx.trailStartOff _ _ (by decide)).run).trans ?_
    refine (bindOk (st FreshCtx.trailCntOff _ _ (by decide)).run).trans ?_
    refine (bindOk (freshLoop_idle (dat S 1) fc S.slots.sPre.slot 0 sClk fun j _ => idle j)).trans ?_
    refine (bindOk hComp).trans ?_
    refine (bindOk (wc _ _).run).trans ?_
    refine (bindOk (wt _ _)).trans ?_
    refine (bindOk (wv _ _)).trans ?_
    have hEqMid :
        ((sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff) (rRead.freeCap - amt)).writeU64
          ((dat S 0) + Dex.totalCapitalOff) (rRead.totCap - amt)).writeU64
          ((dat S 0) + Dex.vaultBalanceOff) (rRead.vaultBal - amt) = sMid3 := by
      change ((sClk.writeU64 ((dat S 1) + PortfolioHeader.capitalOff)
        ((PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital - amt)).writeU64
        ((dat S 0) + Dex.totalCapitalOff) ((Dex.readBytes (c.acctOrEmpty dex).data).totalCapital - amt)).writeU64
        ((dat S 0) + Dex.vaultBalanceOff) ((Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - amt) = sMid3
      rw [← hS0, ← hTc0, ← hVb0]
      exact hMid3Eq
    rw [hEqMid]
  have hMidMem : MemStackOr S.slots.sPre sMid3 (dirtyData S.slots DW) :=
    (d3 _ (d2 _ (d1 _ (stackOnly_weaken _ only)))).weaken fun x hx => by
      obtain ⟨k, hk, hIn⟩ := hx
      refine ⟨k, ?_, hIn⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      rcases hk with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
  exact ⟨(), u, ⟨hStep.trans hCpiExec.run, hMidMem.trans_same hCpiExec.mem,
    Nat.le_trans hCpiExec.spGe (Nat.le_trans alloc.spGe clk.spGe),
    hCpiExec.slotEq, hCpiExec.clockUnixTs, hCpiExec.clockEpoch⟩, hPost⟩

/-- **Op 7, forward.** Compiled `Core.dispatch` commits the flat withdrawal as an `ExitStep`. -/
theorem op7_flat_withdraw_exists (S : LocalTxSetup c M [owner] ix pid) (signed : P.Signed [owner])
    (funded : Funded c M)
    (R : Ready c amt dec bump) (tag : byteArrayRead ix 0 = IxOp.withdrawCollateral) (len : 9 ≤ ix.size)
    (full : byteArrayReadU64 ix 1 = amt) :
    ∃ t, ExitStep P pid Core.dispatch S DW t ∧
      (PortfolioHeader.readBytes ((commitTx c M [owner] t).acctOrEmpty pfl).data).capital =
        (PortfolioHeader.readBytes (c.acctOrEmpty pfl).data).capital - amt ∧
      (Dex.readBytes ((commitTx c M [owner] t).acctOrEmpty dex).data).totalCapital =
        (Dex.readBytes (c.acctOrEmpty dex).data).totalCapital - amt ∧
      (Dex.readBytes ((commitTx c M [owner] t).acctOrEmpty dex).data).vaultBalance =
        (Dex.readBytes (c.acctOrEmpty dex).data).vaultBalance - amt ∧
      ((commitTx c M [owner] t).acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amt ∧
      ((commitTx c M [owner] t).acctOrEmpty destTok).splAmount = (c.acctOrEmpty destTok).splAmount + amt ∧
      ∀ k ∉ [dex, pfl, destTok, vault], (commitTx c M [owner] t).acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨⟨⟩, t, cert, cap, tc, vb, debit, credit⟩ := withdraw_runs S R len full
  have run : Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () t := ((dispatch_route S (Nat.lt_of_lt_of_le
    (by decide) len)).trans (congrArg (TypedChainComposition.route · ACC_MEM_LO S.slots.sPre) tag)).trans cert.run
  have p : ExitStep P pid Core.dispatch S DW t :=
    ⟨constructive_local_step S signed run cert.mem (by svm_slots_writable) funded, run⟩
  have z0 {n : Nat} (h : n ≤ 136) : n ≤ (S.slots.acct ⟨0, slot!⟩).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.dexSize.symm)
  have z3 : 72 ≤ (S.slots.acct ⟨3, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.dstSize.symm)
  have z5 : 72 ≤ (S.slots.acct ⟨5, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.srcSize.symm)
  exact ⟨t, p, (p.readU64 ⟨1, slot!⟩ pfl _ (Nat.le_trans (by decide) (Nat.le_of_eq R.pflSize.symm))).trans cap,
    (p.readU64 ⟨0, slot!⟩ dex _ (z0 (by decide))).trans tc, (p.readU64 ⟨0, slot!⟩ dex _ (z0 (by decide))).trans vb,
    ((p.readU64 ⟨5, slot!⟩ vault 64 z5).trans debit).trans (congrArg (· - amt) ((S.facts 5 slot!).splAmount z5)),
    ((p.readU64 ⟨3, slot!⟩ destTok 64 z3).trans credit).trans (congrArg (· + amt) ((S.facts 3 slot!).splAmount z3)),
    p.view⟩

/-! ## Non-vacuity: a concrete chain on which the withdrawal commits -/

local notation "wProg" => TypedChainComposition.concreteTypedWorld.progId
local notation "wDex" => TypedChainComposition.concreteTypedWorld.dexKey
local notation "wVault" => TypedChainComposition.concreteTypedWorld.vaultKey

/-- A classic SPL token account of mint `⟨6, 6, 6, 6⟩` holding `amount < 256`. -/
def tokenData (owner : Pubkey) (amount : UInt8) : ByteArray :=
  ⟨⟨pubkeyToBytes ⟨6, 6, 6, 6⟩ ++ pubkeyToBytes owner ++ [amount] ++ List.replicate 43 0 ++ [1] ++ List.replicate 56 0⟩⟩

/-- A `Dex` and a flat portfolio with 100 units of capital, the vault holding 100, an empty destination. The
    vault `wVault` is the program address of `["dvlt", wDex, 255]` and is its own SPL authority. -/
def wChain : Chain := WitnessAuto.mkChain 1 [
  ⟨wDex, wProg, 1, ⟨⟨[0x50, 0x44, 0x45, 0x58, 0, 255, 6, 0] ++ pubkeyToBytes ⟨6, 6, 6, 6⟩ ++ pubkeyToBytes wVault ++
    List.replicate 16 0 ++ [100, 0, 0, 0, 0, 0, 0, 0, 100] ++ List.replicate 39 0⟩⟩, false⟩,
  ⟨⟨9, 9, 9, 9⟩, wProg, 1, ⟨⟨[0x50, 0x46, 0x4C, 0x4F] ++ List.replicate 20 0 ++ pubkeyToBytes wDex ++
    pubkeyToBytes ⟨7, 7, 7, 7⟩ ++ [100] ++ List.replicate 887 0⟩⟩, false⟩,
  ⟨wVault, splTokenProgId, 1, tokenData wVault 100, false⟩,
  ⟨⟨8, 8, 8, 8⟩, splTokenProgId, 1, tokenData ⟨7, 7, 7, 7⟩ 0, false⟩,
  ⟨⟨6, 6, 6, 6⟩, splTokenProgId, 1, ⟨⟨List.replicate 44 0 ++ [6, 1] ++ List.replicate 36 0⟩⟩, false⟩]

local notation "WM" => withdrawMetas wDex ⟨9, 9, 9, 9⟩ ⟨7, 7, 7, 7⟩ ⟨8, 8, 8, 8⟩ ⟨6, 6, 6, 6⟩ wVault

/-- `wChain` satisfies every premise of the forward theorem for a withdrawal of 40. -/
theorem wReady : FlatReady wProg wDex ⟨7, 7, 7, 7⟩ ⟨6, 6, 6, 6⟩ wVault (wChain.acctOrEmpty wDex)
    (wChain.acctOrEmpty ⟨9, 9, 9, 9⟩) (wChain.acctOrEmpty wVault) (wChain.acctOrEmpty ⟨6, 6, 6, 6⟩)
    (wChain.acctOrEmpty ⟨8, 8, 8, 8⟩) 40 6 255 := by
  constructor
  case spl =>
    constructor
    all_goals decide +kernel
  case pda => exact TypedChainComposition.concreteTypedWorld.hVaultDerived
  case offCurve => exact TypedChainComposition.concreteTypedWorld.hVaultOff
  all_goals decide +kernel

/-- **Non-vacuity.** On `wChain`, compiled `Core.dispatch` runs `[7, 40]` and the destination receives 40. -/
theorem op7_flat_withdraw_witness : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx wChain WM [⟨7, 7, 7, 7⟩]
    ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩ wProg) = .ok () t ∧
    ((commitTx wChain WM [⟨7, 7, 7, 7⟩] t).acctOrEmpty ⟨8, 8, 8, 8⟩).splAmount = 40 := by
  obtain ⟨t, p, -, -, -, -, credit, -⟩ := op7_flat_withdraw_exists (P := witPolicy) (c := wChain)
    (ix := ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩) (pid := wProg) ⟨by decide +kernel, by decide, by decide,
    by decide +kernel⟩ (fun _ _ => ⟨trivial, id⟩) (by
      unfold Funded
      decide +kernel) wReady (by decide) (by decide) (by decide +kernel)
  exact ⟨t, p.run, credit.trans (by decide +kernel)⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreFlatWithdrawFwd.")

end Percolator.Verify.PromiseCoreFlatWithdrawFwd
