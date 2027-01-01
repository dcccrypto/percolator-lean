/-
  Percolator.Verify.Promise6ProgCompanionSteps — Compiled companion handler footprints and
  direct `CoreRely` discharge (ZERO `CoreRely` premise!) for non-Core-CPI companion ops (#220 Stage 2 / #176 M10).
-/
import Percolator.Insurance.Proofs.ExitFrames
import Percolator.Verify.Promise6ProgCompanionKit
import Percolator.Reward.Proofs.RewardDslEq
import Percolator.Verify.PromiseVaultWithdrawStack
import Percolator.InsuranceModule
import Percolator.Verify.ClosedAccount
import Percolator.PercolatorVault
import Percolator.RewardModule

set_option autoImplicit false
namespace Percolator.Verify.Promise6ProgCompanionSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.TxCpiFrameAuto LeanSVM.Verify.ExitViewAuto
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCompanionFootprints
open Percolator.Verify.Promise6ProgRg Percolator.Verify.Promise6ProgCompanionKit

/-! ## 1. Shared pure/stack `ActFrame` helpers (linear-time, zero branch blowup) -/
private theorem pvClockSlot_act {W : Ptr → Prop} : ActFrame W 40 Percolator.PercolatorVault.getClockSlot := by
  intro s r t hr e
  unfold Percolator.PercolatorVault.getClockSlot at e
  exact (ActFrame.clockWrap (W := W) (fun buf rc =>
    PureM.bind (SvmPeel.PureOp.pureM (m := SolanaM.require (rc == 0) rc)) fun _ =>
      SvmPeel.PureOp.pureM (m := loadU64 buf 0))) s r t hr (by simpa only [bind_assoc] using e)
private theorem verifyRewAuthPda_act {W : Ptr → Prop} {cfg rewAuthPda : AccountView} {bump : UInt8} {pid : Ptr} :
    ActFrame W 144 (Percolator.RewardModule.verifyRewAuthPda cfg rewAuthPda bump pid) := by
  intro s r t hr h
  unfold Percolator.RewardModule.verifyRewAuthPda at h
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
  refine ⟨AccountFrameAuto.StepFrame.of_symexec ((hframe.trans f).weaken_below fun x hx => Or.inl ?_) st', hCfg⟩
  have := x.toNat_lt
  revert hx
  repeat' with_reducible refine or_imp.mpr ⟨?_, ?_⟩
  all_goals
    intro hx
    simp only [WSpan, UInt64.toNat_add, UInt64.toNat_ofNat] at hx
    omega
private theorem reqColMint_act {W : Ptr → Prop} {mint tokProg : AccountView} {dec : UInt8} {kyc : Bool}
    {e1 e2 e3 e4 : UInt64} :
    ActFrame W 0 (LeanSVM.Token2022.requireCollateralMint mint tokProg dec kyc e1 e2 e3 e4) :=
  fun s _ t _ h => by
    obtain ⟨rfl, -⟩ := Token2022Specs.requireCollateralMint_ok_iff.mp h
    exact ⟨AccountFrameAuto.StepFrame.refl W 0 t, CfgEq.refl _⟩
private theorem scalar_act {W : Ptr → Prop} {α : Type} {v : LeanSVM.Verify.Query.Scalar α} :
    ActFrame W 0 v.run := fun s r t _ h => by
  rw [v.valid] at h
  cases hv : v.eval with
  | error e =>
    rw [hv] at h
    cases h
  | ok a =>
    rw [hv] at h
    cases h
    exact ⟨AccountFrameAuto.StepFrame.refl W 0 s, CfgEq.refl _⟩
private theorem log64_act {W : Ptr → Prop} {a b c d e : UInt64} :
    ActFrame W 0 (log64 a b c d e) := fun s _ t _ h => by
  unfold log64 sysLog64 at h
  cases h
  exact ⟨AccountFrameAuto.StepFrame.of_symexec ⟨fun _ _ => rfl, Nat.le_refl _, rfl⟩ (StackStep.refl _ _),
    CfgEq.refl _⟩
private theorem event_emit_act {W : Ptr → Prop} {e : LeanSVM.Verify.Query.Event} :
    ActFrame W 0 e.emit := by
  unfold LeanSVM.Verify.Query.Event.emit
  exact log64_act
private theorem wordStores_act {W : Ptr → Prop} {k : Nat} {p : Ptr} {fs : List (UInt64 × UInt64)}
    {done : SolanaM Unit} (hDone : ActFrame W k done)
    (hFs : ∀ f ∈ fs, ∀ x, WSpan (p + f.1) 8 x → W x) :
    ActFrame W k (LeanSVM.wordStores p fs done) := by
  induction fs with
  | nil => exact hDone
  | cons f rest ih =>
    unfold LeanSVM.wordStores
    refine (ActFrame.bind (k₁ := 0) (k₂ := k) (ActFrame.storeU64 (W := W) (p := p) (o := f.1) (v := f.2)
      (sub := hFs f List.mem_cons_self)) fun _ =>
      ih (fun g hg => hFs g (List.mem_cons_of_mem _ hg))).start (by omega)
private theorem writes_emit_act {W : Ptr → Prop} {k : Nat} {p : Ptr} {w : LeanSVM.Writes}
    {done : SolanaM Unit} (hDone : ActFrame W k done)
    (hW : ∀ f ∈ w.words, ∀ x, WSpan (p + f.1) 8 x → W x) :
    ActFrame W k (w.emit p done) := by
  rw [w.valid]
  exact wordStores_act hDone hW
private theorem rejectMintExt_act {W : Ptr → Prop} {tmData mintLen : UInt64} {ext : UInt16} :
    ActFrame W 0 (Percolator.RewardModule.rejectMintExt tmData mintLen ext) := by
  unfold Percolator.RewardModule.rejectMintExt
  apply ActFrame.start
  case h => foot_go
  case hk => decide
private theorem checkT22MintTlv_act {W : Ptr → Prop} {tmData mintLen : UInt64} :
    ActFrame W 0 (Percolator.RewardModule.checkToken2022MintTlv tmData mintLen) := by
  unfold Percolator.RewardModule.checkToken2022MintTlv
  apply ActFrame.start
  case h => foot_go [rejectMintExt_act]
  case hk => decide
private theorem slotIx_ge {input : Ptr} {accs : List SerializedAccSpec} {ixLen n : UInt64} {a0 pid : Ptr}
    {ix : LeanSVM.ByteSlice} {s s' : SvmState} (hv : ValidSerializedInput s input accs ixLen)
    (h : parseIxOnly input s = .ok (n, a0, ix, pid) s') (hn : 0 < n.toNat)
    (m0 : s.readU8 a0 = ABI.nonDupMarker) : Slot0 input accs ixLen a0 pid := by
  rw [hv.parseIxOnly_valid] at h
  cases h
  have hk : 0 < accs.length := Nat.pos_of_ne_zero fun e => by
    have : (UInt64.ofNat accs.length).toNat = 0 := by
      rw [e]
      rfl
    omega
  exact ⟨hk, rfl, rfl, nonDup_of_marker_on_validInput hv hk m0⟩
private theorem own_of_act {k j sz : Nat} {m : SolanaM Unit} {s t : SvmState}
    {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hk : j < accs.length) (nd : (accs[j]'hk).isDup = false)
    (own : readPubkey s (AccountView.ownerPtr (accPtr input accs j)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hle : sz ≤ (s.readU64 (accPtr input accs j + ABI.accDataLenOffset)).toNat)
    (hr : k ≤ s.stackSp.toNat) (run : m s = .ok () t)
    (hAct : ActFrame (Rec (AccountView.dataPtr (accPtr input accs j)) sz) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  own_frame (hAct s () t hr run).toSymFrame hk nd own rfl hle fun _ hx => hx
private theorem own2_of_act {k j1 j2 sz1 sz2 : Nat} {m : SolanaM Unit} {s t : SvmState}
    {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hk1 : j1 < accs.length) (nd1 : (accs[j1]'hk1).isDup = false)
    (own1 : readPubkey s (AccountView.ownerPtr (accPtr input accs j1)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hle1 : sz1 ≤ (s.readU64 (accPtr input accs j1 + ABI.accDataLenOffset)).toNat)
    (hk2 : j2 < accs.length) (nd2 : (accs[j2]'hk2).isDup = false)
    (own2 : readPubkey s (AccountView.ownerPtr (accPtr input accs j2)) =
      readPubkey s (afterAccsPtr input accs + 8 + ixLen))
    (hle2 : sz2 ≤ (s.readU64 (accPtr input accs j2 + ABI.accDataLenOffset)).toNat)
    (hr : k ≤ s.stackSp.toNat) (run : m s = .ok () t)
    (hAct : ActFrame (fun x => Rec (AccountView.dataPtr (accPtr input accs j1)) sz1 x ∨
      Rec (AccountView.dataPtr (accPtr input accs j2)) sz2 x) k m) :
    SymFrame (OwnData s input accs ixLen) s t :=
  (hAct s () t hr run).toSymFrame.weaken fun _ hx =>
    hx.elim
      (fun h1 => ⟨j1, hk1, nd1, own1, Nat.lt_of_lt_of_le (Rec.iff_sub.mp h1) hle1⟩)
      (fun h2 => ⟨j2, hk2, nd2, own2, Nat.lt_of_lt_of_le (Rec.iff_sub.mp h2) hle2⟩)

/-! ## 2. `InsuranceModule` Ops 4, 5 & 6 (`RequestWithdraw`, `CancelWithdraw`, `Forfeit`) -/

/-- `InsuranceModule` Ops 4, 5 and 6 satisfy `CoreRely` unconditionally. -/
theorem insurance_exit_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId) (hB : AgaveTxBounds c ms sg ix)
    (live : ExistingFunded c ms) (long : 0 < ix.size)
    (op : byteArrayRead ix 0 = 4 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi) := by
  refine executeChainTxnWithCpi_preserves (coreRely_of_accts_eq rfl) fun sPost run => ?_
  have ok : Percolator.Insurance.Audit.insCpiOkL c pid ms sg ix hCpi [] = true := by
    change LeanSVM.Verify.HandlerContract.Contract.succeeded
      (Percolator.InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi)) = true
    rw [run]
    rfl
  have owned := (Percolator.Insurance.Proofs.ExitFrames.exit_of_ok live hB long op ok).owned
  have after : Percolator.Insurance.Audit.runInsCpiL c pid ms sg ix hCpi [] = commitTx c ms sg sPost := by
    change executeChainTxnWithCpi c pid Percolator.InsuranceModule.dispatch ms sg ix hCpi = _
    simp only [executeChainTxnWithCpi, run]
  rw [after] at owned
  refine coreRely_of_external hNe ⟨Nat.le_refl _, fun k a get other => ?_, ?_, fun h => absurd h hSpl⟩
  · refine ⟨a.lamports, Nat.le_refl _, ?_⟩
    rcases owned k with same | ⟨b, _, old, own, _⟩
    · exact same.trans get
    · cases old.symm.trans get
      exact absurd own other
  · intro prog k b other before get own
    rcases owned k with same | ⟨a, b', _, _, now, own', _⟩
    · rcases before with none_ | ⟨a, old, ne⟩
      · cases (none_.symm.trans same.symm).trans get
      · cases (old.symm.trans same.symm).trans get
        exact absurd own ne
    · cases now.symm.trans get
      exact absurd (own.symm.trans own') other

/-! ## 5. `PercolatorVault` Op 6 (`handleCancelWithdrawVault`) & `RewardModule` Op 0 (`handleInitReward`) -/
private theorem query_run_bind {ι α β : Type} {n : Nat} (v : LeanSVM.Verify.Query ι n α)
    (f : α → LeanSVM.Verify.Query ι n β) (p : LeanSVM.Verify.Query.Cursor ι) :
    (v >>= f).run p = (v.run p >>= fun a => (f a).run p) := rfl
private theorem query_run_pure {ι α : Type} {n : Nat} (a : α) (p : LeanSVM.Verify.Query.Cursor ι) :
    (Pure.pure a : LeanSVM.Verify.Query ι n α).run p = Pure.pure a := rfl
theorem vault_op6_foot : HandlerFoot 64 Percolator.PercolatorVault.handleCancelWithdrawVault := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.PercolatorVault.handleCancelWithdrawVault LeanSVM.Verify.Query.Update2.run
    Percolator.PercolatorVault.cancelAction at h
  obtain ⟨⟨vault, receipt, owner, ix, progId⟩, s2, hParse, hBody0⟩ := (bind_ok_iff ..).mp h
  have ⟨hS2, h3, e0, e1, e2, eIx, ePid, nd0, nd1, _⟩ := hv.parseStrict3_ok hParse
  subst e0 e1 e2 eIx ePid
  rw [hS2] at hBody0
  obtain ⟨_, s3, hLen, hBody1⟩ := (bind_ok_iff ..).mp hBody0
  have hS3 : s3 = s := PureM.require _ _ s _ s3 hLen
  rw [hS3] at hBody1
  obtain ⟨a, s4, hRead, hBody2⟩ := (bind_ok_iff ..).mp hBody1
  have hReadProps : s4 = s ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 0)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 0 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvOff.size ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 1)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 1 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvRecOff.size := by
    dsimp only at hRead
    unfold Percolator.PercolatorVault.cancelQuery at hRead
    simp only [query_run_bind, query_run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.writable,
      LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
      LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.specialize,
      LeanSVM.Verify.Query.Key.ptr, Percolator.PercolatorVault.checkPvVault] at hRead
    svm_symexec hRead
    exact ⟨hpost, by assumption, by assumption, by assumption, by assumption⟩
  obtain ⟨rfl, hOwn0, hSz0, hOwn1, hSz1⟩ := hReadProps
  refine own2_of_act (j1 := 0) (j2 := 1) (k := 40)
    (sz1 := Percolator.PercolatorVault.PvOff.size.toNat)
    (sz2 := Percolator.PercolatorVault.PvRecOff.size.toNat)
    (by omega) nd0 hOwn0 (hSz0 ▸ Nat.le_refl _)
    (by omega) nd1 hOwn1 (hSz1 ▸ Nat.le_refl _) (by omega) hBody2 ?_
  dsimp only
  refine (ActFrame.bind (k₁ := 40) (k₂ := 0) pvClockSlot_act fun slot =>
    ActFrame.bind (k₁ := 0) (k₂ := 0) scalar_act fun b =>
      writes_emit_act (writes_emit_act event_emit_act fun f hf x hx => ?_) fun f hf x hx => ?_).start
      (k₂ := 40) (by decide)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact Or.inr (off_rec (by
      simp only
      decide) hx)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals exact Or.inl (off_rec (by
      simp only
      decide) hx)

/-- `PercolatorVault` Op 6 (`CancelWithdrawVault`) satisfies `CoreRely` unconditionally. -/
theorem vault_op6_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.PercolatorVault.handleCancelWithdrawVault ms sg ix hCpi) :=
  coreRely_of_foot vault_op6_foot (by decide) hNe hSys hSpl hB live

/-! ## 5b. `PercolatorVault` Op 10 (`handleReleaseEarlyRequest`) -/
theorem vault_op10_foot : HandlerFoot 64 Percolator.PercolatorVault.handleReleaseEarlyRequest := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.PercolatorVault.handleReleaseEarlyRequest LeanSVM.Verify.Query.Update2.run
    Percolator.PercolatorVault.releaseAction at h
  obtain ⟨⟨vault, receipt, ix, progId⟩, s2, hParse, hBody0⟩ := (bind_ok_iff ..).mp h
  have ⟨hS2, h2, e0, e1, eIx, ePid, nd0, nd1⟩ := hv.parseStrict2_ok hParse
  subst e0 e1 eIx ePid
  rw [hS2] at hBody0
  obtain ⟨_, s3, hLen, hBody1⟩ := (bind_ok_iff ..).mp hBody0
  have hS3 : s3 = s := PureM.require _ _ s _ s3 hLen
  rw [hS3] at hBody1
  obtain ⟨a, s4, hRead, hBody2⟩ := (bind_ok_iff ..).mp hBody1
  have hReadProps : s4 = s ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 0)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 0 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvOff.size ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 1)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 1 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvRecOff.size := by
    dsimp only at hRead
    unfold Percolator.PercolatorVault.releaseQuery at hRead
    simp only [query_run_bind, query_run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.writable,
      LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
      LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.specialize,
      Percolator.PercolatorVault.checkPvVault] at hRead
    svm_symexec hRead
    exact ⟨hpost, by assumption, by assumption, by assumption, by assumption⟩
  obtain ⟨rfl, hOwn0, hSz0, hOwn1, hSz1⟩ := hReadProps
  refine own2_of_act (j1 := 0) (j2 := 1) (k := 40)
    (sz1 := Percolator.PercolatorVault.PvOff.size.toNat)
    (sz2 := Percolator.PercolatorVault.PvRecOff.size.toNat)
    (by omega) nd0 hOwn0 (hSz0 ▸ Nat.le_refl _)
    (by omega) nd1 hOwn1 (hSz1 ▸ Nat.le_refl _) (by omega) hBody2 ?_
  dsimp only
  refine (ActFrame.bind (k₁ := 40) (k₂ := 0) pvClockSlot_act fun slot =>
    ActFrame.bind (k₁ := 0) (k₂ := 0) scalar_act fun b =>
      writes_emit_act (writes_emit_act event_emit_act fun f hf x hx => ?_) fun f hf x hx => ?_).start
      (k₂ := 40) (by decide)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact Or.inr (off_rec (by
      simp only
      decide) hx)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    exact Or.inl (off_rec (by
      simp only
      decide) hx)

/-- `PercolatorVault` Op 10 (`ReleaseEarlyRequest`) satisfies `CoreRely` unconditionally. -/
theorem vault_op10_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.PercolatorVault.handleReleaseEarlyRequest ms sg ix hCpi) :=
  coreRely_of_foot vault_op10_foot (by decide) hNe hSys hSpl hB live
theorem reward_op0_foot : HandlerFoot 256 Percolator.RewardModule.handleInitReward := by
  intro input accs ixLen s t hv hr h
  rw [Percolator.RewardModule.handleInitReward_eq] at h
  unfold Percolator.RewardModule.requireNonDup
    AccountView.requireNonDup at h
  svm_symexec h
  obtain ⟨hk, e0, ep, nd⟩ := slotIx_ge hv hparse (by
    have := UInt64.le_iff_toNat_le.mp hreq.1
    have : (12 : UInt64).toNat = 12 := rfl
    omega) hreq_1
  subst e0 ep
  refine own_of_act (k := 256) (sz := Percolator.RewardModule.RewOff.size.toNat) hk nd hreq_11
    (hreq_13 ▸ Nat.le_refl _) (by omega) h ?_
  unfold LeanSVM.Token2022.checkTokenOr2022ProgWithErr
    LeanSVM.CPI.checkTokenOr2022Prog Percolator.RewardModule.checkInitializedTokAcc
    Percolator.RewardModule.isNativeMint
  apply ActFrame.start
  case h => foot_go [verifyRewAuthPda_act, reqColMint_act, checkT22MintTlv_act, rejectMintExt_act]
  case hk => decide

/-- `RewardModule` Op 0 (`InitReward`) satisfies `CoreRely` unconditionally. -/
theorem reward_op0_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.RewardModule.handleInitReward ms sg ix hCpi) :=
  coreRely_of_foot reward_op0_foot (by decide) hNe hSys hSpl hB live

/-! ## 6. `InsuranceModule` Op 3 (`handleCloseReceipt`) & `PercolatorVault` Op 5 (`handleRequestWithdrawVault`) -/
private theorem wspan_lam {p x : Ptr} (h : WSpan (p + ABI.accLamportsOffset) 8 x) :
    (x - (p + 72)).toNat < 8 := Rec.iff_sub.mp h
private theorem wspan_data0 {p x : Ptr} {k : Nat} (hle : k ≤ 136) (h : WSpan (AccountView.dataPtr p) k x) :
    (x - AccountView.dataPtr p).toNat < 136 := Nat.lt_of_lt_of_le (Rec.iff_sub.mp h) hle
private theorem wspan_data {p c x : Ptr} {k : Nat} (hle : c.toNat + k ≤ 136)
    (h : WSpan (AccountView.dataPtr p + c) k x) : (x - AccountView.dataPtr p).toNat < 136 :=
  Rec.iff_sub.mp (off_rec hle h)
/-- Exactly the bytes a close leaves alone, on the stack too. -/
private theorem closed_only {target dest : AccountView} {total : UInt64} {w : SvmState}
    (boundT : target.toNat + 88 ≤ 2 ^ 64) (boundD : dest.toNat + 88 ≤ 2 ^ 64) {x : Ptr}
    (outside : ¬ (inSpan (target + ABI.accOwnerOffset) 48 x ∨ inSpan (dest + ABI.accLamportsOffset) 8 x)) :
    (HandlerContract.Contract.closedState target dest total w).mem x = w.mem x := by
  have off {acc : AccountView} (bound : acc.toNat + 88 ≤ 2 ^ 64) {d : UInt64} (small : d.toNat < 88) :
      (acc + d).toNat = acc.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
  have own : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := off boundT (by decide)
  have lam : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := off boundT (by decide)
  have len : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := off boundT (by decide)
  have paid : (dest + ABI.accLamportsOffset).toNat = dest.toNat + 72 := off boundD (by decide)
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at outside
  unfold HandlerContract.Contract.closedState
  rw [mem_writePubkey_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega),
    mem_writeU64_outside_span _ _ _ _ (by omega) (by
      unfold inSpan
      omega)]

theorem insurance_op3_footLam : HandlerFootLam 64 Percolator.InsuranceModule.handleCloseReceipt := by
  intro input accs ixLen s t hv hr hSpHi h
  unfold Percolator.InsuranceModule.handleCloseReceipt LeanSVM.Verify.Query.Close.runNoClock
    LeanSVM.Verify.Query.Close.run Percolator.InsuranceModule.closeAction at h
  obtain ⟨⟨receipt, owner, ix, progId⟩, s1, hParse, hBody0⟩ := (bind_ok_iff ..).mp h
  have ⟨hS1, h2, e0, e1, eIx, ePid, nd0, nd1⟩ := hv.parseStrict2_ok hParse
  subst e0 e1 eIx ePid
  rw [hS1] at hBody0
  obtain ⟨_, s2, hLen, hBody1⟩ := (bind_ok_iff ..).mp hBody0
  rw [PureM.require _ _ s _ s2 hLen] at hBody1
  obtain ⟨a, s3, hRead, hBody2⟩ := (bind_ok_iff ..).mp hBody1
  have hReadProps : s3 = s ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 0)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 0 + ABI.accDataLenOffset) = Percolator.InsuranceModule.InsRecOff.size := by
    dsimp only at hRead
    unfold Percolator.InsuranceModule.closeQuery at hRead
    simp only [query_run_bind, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.writable,
      LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
      LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.Key.ptr] at hRead
    svm_symexec hRead
    exact ⟨hpost, by assumption, by assumption⟩
  obtain ⟨hS3, hOwn0, hSz0⟩ := hReadProps
  rw [hS3] at hBody2
  dsimp only [LeanSVM.Verify.Query.Cursor.fixed] at hBody2
  obtain ⟨_, _, clock, h1⟩ := (bind_ok_iff ..).mp hBody2
  rw [← (SvmStep.ok.inj clock).2] at h1
  obtain ⟨_, _, computed, h2⟩ := (bind_ok_iff ..).mp h1
  rw [← (SvmStep.ok.inj computed).2] at h2
  obtain ⟨lam, _, readLam, h3⟩ := (bind_ok_iff ..).mp h2
  rw [((rawLoadU64_ok_iff ..).mp readLam).2] at h3
  obtain ⟨dstLam, _, readDst, h4⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨hDst, same⟩ := (rawLoadU64_ok_iff ..).mp readDst
  rw [same] at h4
  obtain ⟨total, _, sum, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨_, _, hSum, same⟩ := (checkedAdd64_ok_iff ..).mp sum
  rw [same] at h5
  obtain ⟨mem, spLe, slotEq⟩ := ClosedAccount.tail_state h5
  have b0 := slot_nonDup_stride hv (by omega : 0 < accs.length) nd0
  have b1 := slot_nonDup_stride hv (by omega : 1 < accs.length) nd1
  have hDisj01 := slot_nonDup_disj hv (by omega : 0 < accs.length) (by omega : 1 < accs.length) (by omega) nd0 nd1
  have bound0 : (accPtr input accs 0).toNat + 88 ≤ 2 ^ 64 := by omega
  have bound1 : (accPtr input accs 1).toNat + 88 ≤ 2 ^ 64 := by omega
  have h72n : (72 : UInt64).toNat = 72 := rfl
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h48n : (48 : UInt64).toNat = 48 := rfl
  have h8n : (8 : UInt64).toNat = 8 := rfl
  have h40 := u64_add_toNat_noWrap (a := accPtr input accs 0) (b := 40) (by omega)
  have h72 := u64_add_toNat_noWrap (a := accPtr input accs 1) (b := 72) (by omega)
  have frame : ∀ x, ¬ (inSpan (accPtr input accs 0 + ABI.accOwnerOffset) 48 x ∨
      inSpan (accPtr input accs 1 + ABI.accLamportsOffset) 8 x) → t.mem x = s.mem x := fun x hx =>
    (congrFun mem x).trans (closed_only bound0 bound1 hx)
  refine ⟨⟨fun x hx => frame x (fun hit => hx (.inr ?_)), spLe, slotEq⟩, fun k hk ndk hOwnNe => ?_,
    fun k hk ndk hOwnK => ?_⟩
  · have hXlt := x.toNat_lt
    rcases hit with hit | hit
    · change (accPtr input accs 0 + 40).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 0 + 40).toNat + 48 at hit
      refine .inr (.inr ⟨0, by omega, nd0, hOwn0, ?_⟩)
      rw [UInt64.toNat_sub]
      omega
    · change (accPtr input accs 1 + 72).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 1 + 72).toNat + 8 at hit
      refine .inr (.inl ⟨1, by omega, nd1, ?_⟩)
      rw [UInt64.toNat_sub]
      omega
  · have hNe0 : k ≠ 0 := fun e => hOwnNe (e ▸ hOwn0)
    by_cases h1 : k = 1
    · subst h1
      have paid : t.readU64 (accPtr input accs 1 + ABI.accLamportsOffset) = total :=
        (readU64_eq_of_mem_eq fun _ _ => congrFun mem _).trans (ClosedAccount.closed_paid bound0 bound1 (by omega))
      change (s.readU64 (accPtr input accs 1 + ABI.accLamportsOffset)).toNat ≤
        (t.readU64 (accPtr input accs 1 + ABI.accLamportsOffset)).toNat
      rw [paid, hSum, ← hDst]
      exact Nat.le_add_right _ _
    · have bk := slot_nonDup_stride hv hk ndk
      have hDisj0k := slot_nonDup_disj hv (by omega : 0 < accs.length) hk (Ne.symm hNe0) nd0 ndk
      have hDisj1k := slot_nonDup_disj hv (by omega : 1 < accs.length) hk (Ne.symm h1) nd1 ndk
      have h72k := u64_add_toNat_noWrap (a := accPtr input accs k) (b := 72) (by omega)
      rw [readU64_eq_of_memEqRange (s1 := t) (s2 := s) (by omega) fun x hx => frame x (by
        unfold inSpan at hx
        rintro (hit | hit)
        · change (accPtr input accs 0 + 40).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 0 + 40).toNat + 48 at hit
          omega
        · change (accPtr input accs 1 + 72).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 1 + 72).toNat + 8 at hit
          omega)]
      exact Nat.le_refl _
  · by_cases h0 : k = 0
    · subst h0
      exact .inr ((ClosedAccount.closed_empty bound0).of_mem_eq mem).length
    · have bk := slot_nonDup_stride hv hk ndk
      have hDisj0k := slot_nonDup_disj hv (by omega : 0 < accs.length) hk (Ne.symm h0) nd0 ndk
      have h32n : (32 : UInt64).toNat = 32 := rfl
      have h40k := ownerPtr_toNat_of_lt (a := accPtr input accs k) (by omega)
      refine .inl (Eq.trans ?_ hOwnK)
      refine readPubkey_eq_of_memEqRange (by omega) fun x hx => frame x ?_
      unfold inSpan at hx
      rintro (hit | hit)
      · change (accPtr input accs 0 + 40).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 0 + 40).toNat + 48 at hit
        omega
      · change (accPtr input accs 1 + 72).toNat ≤ x.toNat ∧ x.toNat < (accPtr input accs 1 + 72).toNat + 8 at hit
        by_cases h1 : k = 1
        · subst h1
          omega
        · have hDisj1k := slot_nonDup_disj hv (by omega : 1 < accs.length) hk (Ne.symm h1) nd1 ndk
          omega

/-- `InsuranceModule` Op 3 (`CloseReceipt`) satisfies `CoreRely` unconditionally. -/
theorem insurance_op3_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.InsuranceModule.handleCloseReceipt ms sg ix hCpi) :=
  coreRely_of_footLam insurance_op3_footLam (by decide) hNe hSpl hB live
private theorem requestClock_act {W : Ptr → Prop} {n : UInt64} {vault vaultPfl percProg : AccountView} :
    ActFrame W 256 (Percolator.PercolatorVault.requestClock n vault vaultPfl percProg) := by
  intro s r t hr h
  unfold Percolator.PercolatorVault.requestClock at h
  obtain ⟨curSlot, s1, hClk, h1⟩ := (bind_ok_iff ..).mp h
  have pClk := pvClockSlot_act (W := W) s curSlot s1 (by omega) hClk
  have hPost : ∃ mktStart : UInt64, (do
      let mCtx ← stackAlloc 24
      storeU64 mCtx 0 mktStart
      storeU64 mCtx 8 percProg.keyPtr
      storeU64 mCtx 16 (n - 5)
      let _ ← Percolator.PercolatorVault.loadFreshPvNav vault.dataPtr vaultPfl percProg mCtx curSlot 2
      pure curSlot) s1 = .ok r t := by
    split at h1
    · obtain ⟨mktStart, s2, hMkt, h2⟩ := (bind_ok_iff ..).mp h1
      rw [PureM.nextCursor _ s1 mktStart s2 hMkt] at h2
      exact ⟨mktStart, h2⟩
    · obtain ⟨_, s2, hMkt, h2⟩ := (bind_ok_iff ..).mp h1
      cases hMkt
      exact ⟨0, h2⟩
  obtain ⟨mktStart, h2⟩ := hPost
  obtain ⟨mCtx, s3, hAlloc, h3⟩ := (bind_ok_iff ..).mp h2
  have hS3 : mCtx = s1.stackSp - 24 ∧ s3 = { s1 with stackSp := s1.stackSp - 24 } := by
    unfold stackAlloc at hAlloc
    cases hAlloc
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hS3
  obtain ⟨_, s4, hW0, h4⟩ := (bind_ok_iff ..).mp h3
  obtain ⟨_, s5, hW1, h5⟩ := (bind_ok_iff ..).mp h4
  obtain ⟨_, s6, hW2, h6⟩ := (bind_ok_iff ..).mp h5
  obtain ⟨_, s7, hNav, h7⟩ := (bind_ok_iff ..).mp h6
  cases h7
  have hSp1 : 216 ≤ s1.stackSp.toNat := by
    have := pClk.stack.1
    omega
  have hSub24 : (s1.stackSp - 24).toNat = s1.stackSp.toNat - 24 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      have : (24 : UInt64).toNat = 24 := rfl
      omega))
  have hFrame24 : SymFrame (fun _ => False) s1 s6 ∧ StackStep s1 s6 24 ∧ CfgEq s1 s6 := by
    unfold storeU64 at hW0 hW1 hW2
    cases hW0
    cases hW1
    cases hW2
    have hSpLt := s1.stackSp.toNat_lt
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have hAdd8 := u64_add_toNat_noWrap (a := s1.stackSp - 24) (b := 8) (by omega)
    have hAdd16 := u64_add_toNat_noWrap (a := s1.stackSp - 24) (b := 16) (by omega)
    have hNW0 : (s1.stackSp - 24 + 0).toNat + 8 ≤ 2 ^ 64 := by
      rw [u64_add_0]
      omega
    refine ⟨⟨fun x hx => ?_, by
      simp only [writeU64_stackSp]
      omega, rfl⟩, ⟨by
      simp only [writeU64_stackSp]
      omega, by
      simp only [writeU64_stackSp]
      omega⟩, CfgEq.refl _⟩
    have hNot : s1.stackSp.toNat ≤ x.toNat := Nat.le_of_not_lt (fun hlt => hx (.inl hlt))
    rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by
      unfold inSpan at hin
      omega)]
    rw [mem_writeU64_outside_span _ _ x _ (by omega) (fun hin => by
      unfold inSpan at hin
      omega)]
    rw [mem_writeU64_outside_span _ _ x _ hNW0 (fun hin => by
      unfold inSpan at hin
      rw [u64_add_0] at hin
      omega)]
  have pNav : ActPost W 192 s6 t := (Percolator.Verify.PromiseVaultWithdrawStack.navUses vault.dataPtr vaultPfl percProg
    (s1.stackSp - 24) r 2 s6 _ t (by
      have := hFrame24.2.1.1
      omega) hNav).mono (V := W) (fun _ => False.elim) (Nat.le_refl _)
  have p24 : ActPost W 24 s1 s6 :=
    ⟨AccountFrameAuto.StepFrame.of_symexec (W := W) (hFrame24.1.weaken fun _ => False.elim) hFrame24.2.1, hFrame24.2.2⟩
  exact pClk.trans_same (p24.trans_same pNav)
theorem vault_op5_foot : HandlerFoot 320 Percolator.PercolatorVault.handleRequestWithdrawVault := by
  intro input accs ixLen s t hv hr h
  unfold Percolator.PercolatorVault.handleRequestWithdrawVault Percolator.PercolatorVault.requireNonDup
    LeanSVM.Verify.Query.Update2.run Percolator.PercolatorVault.requestAction at h
  svm_symexec h
  obtain ⟨hk0, e0, ep, nd0⟩ := slotIx_ge hv hparse (by
    have := UInt64.le_iff_toNat_le.mp hreq
    have : (5 : UInt64).toNat = 5 := rfl
    omega) hreq_1
  subst e0 ep
  have hLen5 : 5 ≤ accs.length := by
    rw [hv.parseIxOnly_valid] at hparse
    cases hparse
    have h5 := UInt64.le_iff_toNat_le.mp hreq
    have hlt := hv.lenLt64
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt] at h5
    have : (5 : UInt64).toNat = 5 := rfl
    omega
  have e1 : receipt = accPtr input accs 1 := by
    have hnc := hv.nextCursor_at (k := 0) (by omega)
    rw [hnc] at hcursor
    cases hcursor
    rfl
  have nd1 : (accs[1]'(by omega)).isDup = false := nonDup_of_marker_on_validInput hv (by omega) (e1 ▸ hreq_2)
  subst e1
  obtain ⟨a, s4, hRead, hBody⟩ := (bind_ok_iff ..).mp h
  have hReadProps : s4 = s ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 0)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 0 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvOff.size ∧
      readPubkey s (AccountView.ownerPtr (accPtr input accs 1)) = readPubkey s (afterAccsPtr input accs + 8 + ixLen) ∧
      s.readU64 (accPtr input accs 1 + ABI.accDataLenOffset) = Percolator.PercolatorVault.PvRecOff.size := by
    dsimp only at hRead
    unfold Percolator.PercolatorVault.requestQuery at hRead
    simp only [query_run_bind, query_run_pure, LeanSVM.Verify.Query.check, LeanSVM.Verify.Query.writable,
      LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.size,
      LeanSVM.Verify.Query.tag, LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.arg,
      LeanSVM.Verify.Query.specialize, LeanSVM.Verify.Query.Key.ptr,
      Percolator.PercolatorVault.checkPvVault] at hRead
    svm_symexec hRead
    exact ⟨hpost, by assumption, by assumption, by assumption, by assumption⟩
  obtain ⟨rfl, hOwn0, hSz0, hOwn1, hSz1⟩ := hReadProps
  refine own2_of_act (j1 := 0) (j2 := 1) (k := 256)
    (sz1 := Percolator.PercolatorVault.PvOff.size.toNat)
    (sz2 := Percolator.PercolatorVault.PvRecOff.size.toNat)
    (by omega) nd0 hOwn0 (hSz0 ▸ Nat.le_refl _)
    (by omega) nd1 hOwn1 (hSz1 ▸ Nat.le_refl _) (by omega) hBody ?_
  dsimp only
  refine (ActFrame.bind (k₁ := 256) (k₂ := 0) requestClock_act fun slot =>
    ActFrame.bind (k₁ := 0) (k₂ := 0) scalar_act fun b =>
      writes_emit_act (writes_emit_act event_emit_act fun f hf x hx => ?_) fun f hf x hx => ?_).start
      (k₂ := 256) (by decide)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact Or.inr (off_rec (by
      simp only
      decide) hx)
  · simp only [LeanSVM.Writes.put, LeanSVM.Writes.nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl
    exact Or.inl (off_rec (by
      simp only
      decide) hx)

/-- `PercolatorVault` Op 5 (`RequestWithdrawVault`) satisfies `CoreRely` unconditionally. -/
theorem vault_op5_coreRely {w : TypedWorld} {pid : Pubkey} {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hNe : pid ≠ w.progId) (hSys : pid ≠ Pubkey.zero) (hSpl : pid ≠ splTokenProgId)
    (hB : AgaveTxBounds c ms sg ix) (live : ExistingFunded c ms) :
    CoreRely w c (executeChainTxnWithCpi c pid Percolator.PercolatorVault.handleRequestWithdrawVault ms sg ix hCpi) :=
  coreRely_of_foot vault_op5_foot (by decide) hNe hSys hSpl hB live

end Percolator.Verify.Promise6ProgCompanionSteps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompanionSteps."
