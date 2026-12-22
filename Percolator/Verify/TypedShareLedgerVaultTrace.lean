import Percolator.Verify.TypedShareLedgerVaultWithdrawFinal

namespace Percolator.Verify.TypedShareLedgerVaultTrace

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedShareLedgerVaultWithdrawFinal
open LeanSVM.Verify.TxCommitFrame

/-- All writes before payment precede slot three, including both rent-transfer words. -/
theorem withdraw_suffix_frame {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ x, (b.slotPtr 3).toNat ≤ x.toNat → u.mem x = b.sPre.mem x := by
  have valid := b.validInputWithCpi defaultCpiHandler
  have length : 11 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have order (j : Fin 11) (low : j.val ≤ 3) :
      (b.slotPtr j.val).toNat ≤ (b.slotPtr 3).toNat := by
    change (accPtr ACC_MEM_LO b.specs j.val).toNat ≤ (accPtr ACC_MEM_LO b.specs 3).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := b.specs) low (by omega : 3 ≤ b.specs.length)
    omega
  have before (j : Fin 11) (lt : j.val < 3) :
      (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat := by
    have disj := slotDisjoint (b := b) (i := j) (j := 3) (by
      intro same
      have := congrArg Fin.val same
      omega) (nd j) (nd 3)
    have ord := order j (by omega)
    unfold SlotDisjoint at disj
    change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + 10240 ≤ (b.slotPtr 3).toNat ∨
      (b.slotPtr 3).toNat + 88 + (b.acct 3).data.size + 10240 ≤ (b.slotPtr j.val).toNat at disj
    omega
  intro x high
  apply frame x
  rintro (stack | data | rent | refund)
  · have info : ACC_MEM_LO.toNat ≤ (b.slotPtr 3).toNat := (b.slot_info (nd 3)).1
    have above : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega
  · obtain ⟨j, member, nj, hit⟩ := data
    have small : j.val < 3 := by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with eq | eq
      all_goals omega
    have bound := before j small
    have info := b.slot_info (nd j)
    have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at hit
    unfold inSpanNat at hit
    rw [dp] at hit
    omega
  · have bound : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤
        (b.slotPtr 3).toNat := before 1 (by decide)
    have info : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (nd 1)).2.1
    have addr : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
       u64_add_toNat_noWrap (a := b.slotPtr 1) (b := ABI.accLamportsOffset) (by
      change _ + 72 < 2 ^ 64
      omega)
    unfold inSpan at rent
    rw [addr] at rent
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 8 at rent
    omega
  · have bound : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤
        (b.slotPtr 3).toNat := before 2 (by decide)
    have info : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (b.slot_info (nd 2)).2.1
    have addr : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 :=
      u64_add_toNat_noWrap (a := b.slotPtr 2) (b := ABI.accLamportsOffset) (by
      change _ + 72 < 2 ^ 64
      omega)
    unfold inSpan at refund
    rw [addr] at refund
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 8 at refund
    omega

private theorem cursor_of_suffix {s v : SvmState} {cur next : Ptr}
    (frame : ∀ x, cur.toNat ≤ x.toNat → v.mem x = s.mem x) (window : AccWindow cur)
    (cursor : AccountView.nextCursor cur s = .ok next s) :
    AccountView.nextCursor cur v = .ok next v := by
  have byte : v.readU8 cur = s.readU8 cur := frame cur (Nat.le_refl _)
  have addr : (cur + ABI.accDataLenOffset).toNat = cur.toNat + 80 :=
    u64_add_ofNat_toNat_noWrap (by
      change cur.toNat + 80 < 2 ^ 64
      have := window.2
      omega)
  have word : v.readU64 (cur + ABI.accDataLenOffset) = s.readU64 (cur + ABI.accDataLenOffset) := by
    apply readU64_eq_of_memEqRange (by
      rw [addr]
      have := window.2
      omega)
    intro x hit
    apply frame x
    unfold inSpan at hit
    rw [addr] at hit
    omega
  simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte] at cursor ⊢
  split at cursor
  all_goals simp_all [rawLoadU64, SolanaM.bind]

private theorem withdraw_trail_nondup {specs : List SerializedAccSpec} {ixLen : UInt64}
    {pre s v w : SvmState} {buf : Ptr} {i count : UInt64}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (headers : ∀ j, j < specs.length → 3 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s v)
    (start remaining : Nat) (lower : 3 ≤ start) (length : i.toNat + remaining = count.toNat)
    (bound : count.toNat ≤ 8) (fit : start + remaining ≤ specs.length)
    (run : appendTrailReadonlyLoop (accPtr ACC_MEM_LO specs start) (buf + 152) (buf + 672)
      i count v = .ok () w) :
    ∀ j, ∀ (_ : start ≤ j) (_ : j < start + remaining), (specs[j]'(by omega)).isDup = false :=
  vault_trail_nondup (budget := 1208) (mOff := 152) (iOff := 672) (maxTrail := 8)
    (lowBound := 3) valid headers bg sc (by decide) (by decide) (by decide)
    start remaining lower length bound fit run

private theorem withdraw_transfer_checked
    {specs : List SerializedAccSpec} {ixLen : UInt64} {pre : SvmState}
    {perc trail : AccountView} {accs amount vk count : Ptr} {bump : UInt8} {s t : SvmState}
    (valid : ValidSerializedInput pre ACC_MEM_LO specs ixLen)
    (headers : ∀ j, j < specs.length → 3 ≤ j →
      s.readU8 (accPtr ACC_MEM_LO specs j) = pre.readU8 (accPtr ACC_MEM_LO specs j) ∧
      AccountView.nextCursor (accPtr ACC_MEM_LO specs j) s = .ok (accPtr ACC_MEM_LO specs (j + 1)) s)
    (fit : 11 + count.toNat ≤ specs.length)
    (trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs 11)
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (s.readU64 (accs + k)))
    (run : cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count s = .ok () t) :
    count.toNat ≤ 8 ∧ ∀ j, ∀ (_ : 11 ≤ j) (_ : j < 11 + count.toNat),
      (specs[j]'(by omega)).isDup = false := by
  obtain ⟨buf, s17, bound, bg, sc17, _, _, _, run⟩ :=
    withdraw_transfer7_prefix room hi windows run
  refine ⟨bound, ?_⟩
  by_cases positive : 0 < count
  · simp only [positive, ite_true] at run
    obtain ⟨_, v, trailRun, run⟩ := (bind_ok_iff ..).mp run
    simp only [u64_add_assoc, UInt64.reduceAdd, trailEq positive] at trailRun
    exact withdraw_trail_nondup valid headers bg sc17 11 count.toNat (by decide)
      (by simp) bound fit trailRun
  · have zero : count.toNat = 0 := by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change count.toNat ≤ 0 at bound
      omega
    intro j low high
    omega

/-- The serialized suffix retains both cursor inputs, even when a slot is a duplicate. -/
private theorem withdraw_suffix_headers {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (hCpi : VerifyCpiHandler)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ j, j < b.specs.length → 3 ≤ j →
      u.readU8 (b.slotPtr j) = (b.sPreCpi hCpi).readU8 (b.slotPtr j) ∧
      AccountView.nextCursor (b.slotPtr j) u = .ok (b.slotPtr (j + 1)) u := by
  intro j hj lower
  have valid := b.validInputWithCpi hCpi
  have length : 11 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have order : (b.slotPtr 3).toNat ≤ (b.slotPtr j).toNat := by
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat
    rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
    have := accOffsetNat_mono (accs := b.specs) lower (Nat.le_of_lt hj)
    omega
  have suffix : ∀ x, (b.slotPtr j).toNat ≤ x.toNat → u.mem x = (b.sPreCpi hCpi).mem x := by
    intro x high
    exact withdraw_suffix_frame b nd frame x (Nat.le_trans order high)
  have byte : u.readU8 (b.slotPtr j) = (b.sPreCpi hCpi).readU8 (b.slotPtr j) :=
    suffix _ (Nat.le_refl _)
  refine ⟨byte, ?_⟩
  have cursor := valid.nextCursor_at hj
  change AccountView.nextCursor (b.slotPtr j) (b.sPreCpi hCpi) =
    .ok (b.slotPtr (j + 1)) (b.sPreCpi hCpi) at cursor
  by_cases nondup : b.specs[j].isDup = false
  · let L := originalSlotLayoutOfValid valid
    let i : OriginalSlotIndex b.specs := ⟨⟨j, hj⟩, nondup⟩
    have window : AccWindow (b.slotPtr j) := by
      refine ⟨L.above i, ?_⟩
      have fits : (b.slotPtr j).toNat + 88 + L.origLen i + 10240 < 2 ^ 64 := L.fits i
      omega
    exact cursor_of_suffix suffix window cursor
  · have duplicate : b.specs[j].isDup = true := by
      cases h : b.specs[j].isDup with
      | false => exact False.elim (nondup h)
      | true => rfl
    have slot := valid.slotsValid j hj
    simp only [ValidAccSlot, duplicate, ite_true] at slot
    have marker : (b.sPreCpi hCpi).readU8 (b.slotPtr j) ≠ ABI.nonDupMarker := by
      change (b.sPreCpi hCpi).readU8 (accPtr ACC_MEM_LO b.specs j) ≠ _
      rw [slot.1]
      exact slot.2
    simp only [AccountView.nextCursor, rawLoadU8, bind, SolanaM.bind, byte,
      beq_eq_false_iff_ne.mpr marker, Bool.false_eq_true, ite_false] at cursor ⊢
    exact congrArg (fun p => SvmStep.ok p u) (SvmStep.ok.inj cursor).1

private theorem trail_path_of_suffix {pre u : SvmState} {cur : AccountView} {trails : List AccountView}
    (path : TakeoverTrailPath pre cur trails)
    (agree : ∀ a ∈ trails, ∀ x, a.toNat ≤ x.toNat → u.mem x = pre.mem x) :
    TakeoverTrailPath u cur trails := by
  induction path with
  | nil cur => exact .nil cur
  | last cur window => exact .last cur window
  | @step cur next rest window cursor tail ih =>
    refine .step window (cursor_of_suffix (agree cur (by simp)) window cursor) ?_
    exact ih (fun a member => agree a (List.mem_cons_of_mem cur member))

/-- Successful withdrawal payment checks the complete original trailing-account path. -/
theorem withdraw_trail_checked {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {u t : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (fit : 11 + nm.toNat ≤ metas.length)
    (trailEq : 0 < nm → mk = b.slotPtr 11)
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (positive : payout > 0)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    nm.toNat ≤ 8 ∧ ∃ trails : List AccountView,
      trails.length = nm.toNat ∧ TakeoverTrailPath u mk trails ∧
      ∀ a ∈ trails, ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i := by
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, _, _⟩ :=
    withdraw_pos_payout_execution positive (by omega) hi run
  have stagedFrame : MemStackOr b.sPre staged (withdrawFootprint b) :=
    frame.trans_same (MemStackOr.weaken (fun _ impossible => impossible.elim) prep)
  have headers := withdraw_suffix_headers b hCpi nd stagedFrame
  have low := stack.1
  have high := stack.2
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      AccWindow (staged.readU64 (accs + k)) := by
    intro k member
    have hit : staged.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
          (fun off => staged.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.cons.injEq, and_true] at bindings
    obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := bindings
    have win (i : Fin 11) : AccWindow (b.slotPtr i.val) := by
      have info := b.slot_info (nd i)
      refine ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) info.1, ?_⟩
      have := info.2.1
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq
    · rw [eq, dex]
      exact win 4
    · rw [eq, pfl]
      exact win 5
    · rw [eq, auth]
      exact win 6
    · rw [eq, dest]
      exact win 3
    · rw [eq, mint]
      exact win 7
    · rw [eq, dv]
      exact win 8
    · rw [eq, tok]
      exact win 9
  have checked := withdraw_transfer_checked (b.validInputWithCpi hCpi) headers
    (by simpa only [TxSlotBundle.specs, txAccSpecs_length] using fit) trailEq (by omega) (by omega) windows transfer
  let full := mkCanonBundle (progId := progId) b.hB (Nat.le_refl metas.length)
  have trailNd (j : Fin metas.length) (lo : 11 ≤ j.val) (high : j.val < 11 + nm.toNat) :
      full.nonDup j = true := by
    have nondup := checked.2 j.val lo high
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact nondup
  let trails := (List.range' 11 nm.toNat).map full.slotPtr
  refine ⟨checked.1, trails, ?_, ?_, ?_⟩
  · simp only [trails, List.length_map, List.length_range']
  · by_cases positive : 0 < nm
    · rw [trailEq positive]
      apply trail_path_of_suffix (takeover_bundle_trail_path full hCpi 11 nm.toNat fit trailNd)
      intro av member x above
      obtain ⟨j, hjRange, rfl⟩ := List.mem_map.mp member
      have range := List.mem_range'.mp hjRange
      have jlo : 3 ≤ j := by omega
      have jhi : j < b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        omega
      have valid := b.validInputWithCpi hCpi
      have order : (b.slotPtr 3).toNat ≤ (full.slotPtr j).toNat := by
        change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs j).toNat
        rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
        have := accOffsetNat_mono (accs := b.specs) jlo (Nat.le_of_lt jhi)
        omega
      exact withdraw_suffix_frame b nd frame x (Nat.le_trans order above)
    · have zero : nm.toNat = 0 := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change nm.toNat ≤ 0 at this
        omega
      simp only [trails, zero, List.range'_zero, List.map_nil]
      exact .nil _
  · exact takeover_bundle_trail_slots full hCpi 11 nm.toNat fit trailNd


private theorem withdraw_nav_execution
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {n slot : UInt64}
    {ix : LeanSVM.ByteSlice} {s t : SvmState}
    (valid : SpanValid a.vault.dataPtr PvOff.size)
    (enough : 11 ≤ n.toNat) (bound : n.toNat ≤ 255)
    (room : 2296 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwNav a n ix slot s = .ok () t) :
    ∃ (mkt ctx cap nav nm : UInt64) (u v aligned : SvmState),
      MemStackOr s u (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
      (u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
        (s.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
          min (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat ∧
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 u = .ok (cap, nav) v ∧
      SymExec.SymFrame (fun _ => False) u v ∧
      MathSpecs.StackStep s v 216 ∧
      SymExec.SymFrame (fun _ => False) v aligned ∧
      MathSpecs.StackStep s aligned 2296 ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true v = .ok () aligned ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mkt nm aligned = .ok () t ∧
      11 + nm.toNat ≤ n.toNat ∧
      (0 < nm → ∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        AccountView.nextCursor a.percProg w = .ok mkt w) ∧
      (∃ w, MemStackOr s w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8) ∧
        w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size) ∧
      DepositCfg s aligned ∧ u.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, navRun, h4, h5, h6, h7, spotRun, tail,
    h10, h11, h12, hU1, hU2, hSp, vRoom⟩ :=
    withdraw_nav_execution_core valid enough bound room hi run
  have cfgNav := deposit_nav_config navRun
  have cfgSpot := deposit_spot_config vRoom spotRun
  exact ⟨mkt, ctx, cap, nav, nm, u, v, aligned, h1, h2, navRun, h4, h5, h6, h7, spotRun, tail,
    h10, h11, h12, ⟨cfgSpot.1.trans (cfgNav.1.trans hU1), cfgSpot.2.trans (cfgNav.2.trans hU2)⟩, hSp⟩

private theorem withdraw_bundle {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : WithdrawEntry ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) a) :
    ∃ b : TxSlotBundle c metas signers ix progId 11,
      (∀ i, b.nonDup i = true) ∧
      [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
        a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
  obtain ⟨b0, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := withdraw_entry_bundle bounds entry
  let b : TxSlotBundle c metas signers ix progId 11 := mkCanonBundle bounds b0.hLen
  have fixed : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10] := by
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    rfl
  refine ⟨b, ?_, fixed⟩
  intro i
  have member : b.slotPtr i.val ∈ [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl,
      a.vaultAuthPda, a.mint, a.dexVault, a.tokProg, a.percProg] := by
    rw [fixed]
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
        i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 := by omega
    rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [eq, List.mem_cons, List.not_mem_nil, or_false, true_or, or_true]
  have valid := b.validInputWithCpi hCpi
  have nd := nonDup_of_marker_on_validInput valid (by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    exact Nat.lt_of_lt_of_le i.isLt b.hLen) (entry.markers _ member)
  simpa only [b, mkCanonBundle, TxSlotBundle.specs, Bool.not_eq_true'] using nd

private theorem withdraw_b1_execution_config
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (disjoint : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB1 a ix slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 16 ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (ix.ptr + 1) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        s.readU64 (a.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwB2 a (s.readU64 (ix.ptr + 1))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧ DepositCfg s u :=
  withdraw_b1_execution_config_core vspan rspan disjoint room hi run

private theorem withdraw_b2_execution_config
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {current burn payout mk nm : UInt64}
    {s t : SvmState} (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disjoint : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (queued : s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ≤ current)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwB2 a burn current payout mk nm s = .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
      (current = burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
        s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.vault) =
          readPubkey s (a.receipt.dataPtr + PvRecOff.vault)) ∧
      Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t ∧ DepositCfg s u :=
  withdraw_b2_execution_config_core rspan ospan disjoint room hi covered queued run

private theorem withdraw_clock_execution {s t : SvmState} {slot : UInt64}
    (room : 40 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) :
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 40 ∧ DepositCfg s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  have cfg := deposit_clock_config hclock
  refine ⟨by svm_frame_close, hstack, ?_⟩
  simpa only [DepositCfg, hs₁, SymExec.withStackSp] using cfg

private theorem withdraw_payment_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat)
    (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails,
      ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i,
      (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i)
    (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (ledger : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers u))
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (positive : payout > 0)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) :=
  withdraw_payment_preserves_shared b nd bindings handler unlinked room hi trailing
    trailLength trailPath trailSlots entryLengths pflSize env ledger frame positive run


private theorem withdraw_untracked_frame {progId vault target rec : Pubkey} {c post : Chain}
    {keys : List Pubkey} {dead : Nat}
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (frame : AgaveAuto.AccountFrame c post (fun k => k = target ∨ k = rec))
    (different : target ≠ vault) (receipt : VaultRecBound progId target c rec)
    (oldSize : PvOff.size.toNat ≤ (c.acctOrEmpty target).data.size)
    (postSize : PvOff.size.toNat ≤ (post.acctOrEmpty target).data.size)
    (postRec : ¬ VaultRecBound progId vault post rec) :
    VaultShareLedgerInv progId vault keys dead post := by
  have oldPool : ¬ VaultRecBound progId vault c target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at oldSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) oldSize
  have postPool : ¬ VaultRecBound progId vault post target := by
    rintro ⟨a, lookup, _, size, _⟩
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, size] at postSize
    exact (by decide : ¬ PvOff.size.toNat ≤ vaultReceiptLayout.size) postSize
  have oldRec : ¬ VaultRecBound progId vault c rec := by
    rintro ⟨a, lookup, _, _, _, binding⟩
    obtain ⟨b, before, _, _, _, targetBinding⟩ := receipt
    have equal := Option.some.inj (lookup.symm.trans before)
    subst b
    exact different (targetBinding.symm.trans binding)
  have receiptEq (k : Pubkey) : VaultRecBound progId vault post k ↔ VaultRecBound progId vault c k := by
    by_cases pool : k = target
    · subst k
      exact iff_of_false postPool oldPool
    · by_cases recEq : k = rec
      · subst k
        exact iff_of_false postRec oldRec
      · exact withdraw_clean_receipt_iff_shared frame (not_or.mpr ⟨pool, recEq⟩)
  have dataEq (k : Pubkey) (clean : ¬ (k = target ∨ k = rec)) (a : ChainAcct)
      (lookup : c.accts k = some a) : (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    obtain ⟨b, after, _, data, _⟩ := frame.present k a clean lookup
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup, AgaveAuto.acctOrEmpty_eq_of_lookup after, data]
  have vaultClean : ¬ (vault = target ∨ vault = rec) :=
    not_or.mpr ⟨Ne.symm different, inv.vaultLive.ne_receipt receipt⟩
  obtain ⟨a, lookup, owner, size, magic⟩ := inv.vaultLive
  obtain ⟨b, after, bo, bd, _⟩ := frame.present vault a vaultClean lookup
  have live : isLiveVault progId post vault :=
    ⟨b, after, bo.trans owner, bd ▸ size, bd ▸ magic⟩
  have vaultData := dataEq vault vaultClean a lookup
  have listedData (k : Pubkey) (member : k ∈ keys) :
      (post.acctOrEmpty k).data = (c.acctOrEmpty k).data := by
    have r := inv.receipts.sound k member
    have clean : ¬ (k = target ∨ k = rec) := by
      rintro (pool | recEq)
      · exact oldPool (pool ▸ r)
      · exact oldRec (recEq ▸ r)
    obtain ⟨a, lookup, _⟩ := r
    exact dataEq k clean a lookup
  apply vault_ledger_of_fields receiptEq live
  · exact congrArg (fun d => (byteArrayReadU64 d PvOff.totalShares.toNat).toNat) vaultData
  · exact congrArg (fun d => (byteArrayReadU64 d PvOff.totalPendingShares.toNat).toNat) vaultData
  · intro k member
    exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.shares.toNat).toNat) (listedData k member)
  · intro k member
    exact congrArg (fun d => (byteArrayReadU64 d PvRecOff.pendingWithdrawShares.toNat).toNat)
      (listedData k member)
  · exact inv

private theorem withdraw_entry_receipt {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (recOwner : (b.acct 1).owner = progId) (recSize : (b.acct 1).data.size = PvRecOff.size.toNat)
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0) :
    VaultRecBound progId (b.key 0) c (b.key 1) ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat = vaultSharesOf c (b.key 1) ∧
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat = vaultPendingOf c (b.key 1) := by
  have pre32 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 4 ≤ (b.acct i).data.size) :
      b.sPre.readU32 (b.dataPtr i.val + off) = byteArrayReadU32 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU32 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have pre64 (i : Fin 11) (nd : b.nonDup i = true) (off : UInt64)
      (fit : off.toNat + 8 ≤ (b.acct i).data.size) :
      b.sPre.readU64 (b.dataPtr i.val + off) = byteArrayReadU64 (b.acct i).data off.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readU64 c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) off.toNat fit
  have preKey : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) =
      byteArrayReadPubkey (b.acct 1).data PvRecOff.vault.toNat := by
    simpa only [Fin.val_one, UInt64.ofNat_toNat, TxSlotBundle.sPre, TxSlotBundle.dataPtr,
      TxSlotBundle.slotPtr, TxSlotBundle.specs, TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta]
      using serializeTx_slot_readPubkey c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le (by decide : 1 < 11) b.hLen) (b.hNonDup 1 (nd 1))
        PvRecOff.vault.toNat (by
          change PvRecOff.vault.toNat + 32 ≤ (b.acct 1).data.size
          rw [recSize]
          decide)
  have oldLookup : c.accts (b.key 1) = some (b.acct 1) := by
    cases lookup : c.accts (b.key 1) with
    | none =>
      have zero : (b.acct 1).data.size = 0 := by
        change (c.acctOrEmpty (b.key 1)).data.size = 0
        simp [Chain.acctOrEmpty, lookup]
      rw [recSize] at zero
      exact False.elim ((by decide : PvRecOff.size.toNat ≠ 0) zero)
    | some a =>
      have account : b.acct 1 = a := AgaveAuto.acctOrEmpty_eq_of_lookup lookup
      rw [account]
  have oldRec : VaultRecBound progId (b.key 0) c (b.key 1) := by
    refine ⟨b.acct 1, oldLookup, recOwner, recSize, ?_, ?_⟩
    · exact (pre32 1 (nd 1) PvRecOff.magic (by
      rw [recSize]
      decide)).symm.trans oldMagic
    · exact preKey.symm.trans oldBinding
  refine ⟨oldRec, ?_, ?_⟩
  · exact congrArg UInt64.toNat (pre64 1 (nd 1) PvRecOff.shares (by
      rw [recSize]
      decide))
  · exact congrArg UInt64.toNat (pre64 1 (nd 1) PvRecOff.pendingWithdrawShares (by
      rw [recSize]
      decide))

private theorem withdraw_original_lengths {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {u : SvmState} (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true) (frame : MemStackOr b.sPre u (withdrawFootprint b)) :
    ∀ i, (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
      (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i := by
  intro i
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
    change L.slotPtr i + ABI.accLamportsOffset + 8 = _
    rw [u64_add_assoc]
    rfl
  rw [addr]
  have valid := b.validInputWithCpi hCpi
  have preLength : ((b.sPreCpi hCpi).readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = L.origLen i := by
    have h := valid.slotsValid i.val.val i.val.isLt
    have ihi : i.val.val < b.specs.length := i.val.isLt
    have nondup : (b.specs[i.val.val]'ihi).isDup = false := i.property
    unfold ValidAccSlot at h
    split at h
    · rename_i duplicate
      exact False.elim (Bool.false_ne_true (nondup.symm.trans duplicate))
    · exact congrArg UInt64.toNat h.2.2.2.2.2.2.2.1
  by_cases early : i.val.val < 11
  · let j : Fin 11 := ⟨i.val.val, early⟩
    have after := ((withdraw_pre_cpi_facts b nd frame).1 j).2
    have head := (b.slot_info (nd j)).2.2.2.2.2.2.1
    have before : ((b.sPreCpi hCpi).readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat =
        (b.acct j).data.size := by
      rw [b.sPreCpi_readU64, head]
      exact deposit_size_nat b j (nd j)
    exact after.trans (before.symm.trans preLength)
  · have jhi : i.val.val < b.specs.length := i.val.isLt
    have order : (b.slotPtr 3).toNat ≤ (L.slotPtr i).toNat := by
      change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (accPtr ACC_MEM_LO b.specs i.val.val).toNat
      rw [valid.accPtr_toNat (by omega), valid.accPtr_toNat (by omega)]
      have := accOffsetNat_mono (accs := b.specs) (by omega : 3 ≤ i.val.val) (Nat.le_of_lt jhi)
      omega
    have fits := L.fits i
    have off : (L.slotPtr i + ABI.accDataLenOffset).toNat = (L.slotPtr i).toNat + 80 :=
      u64_add_toNat_noWrap (by
        change (L.slotPtr i).toNat + 80 < 2 ^ 64
        omega)
    have same : u.readU64 (L.slotPtr i + ABI.accDataLenOffset) =
        (b.sPreCpi hCpi).readU64 (L.slotPtr i + ABI.accDataLenOffset) := by
      apply readU64_eq_of_memEqRange (by
        rw [off]
        omega)
      intro x hit
      apply withdraw_suffix_frame b nd frame x
      unfold inSpan at hit
      rw [off] at hit
      omega
    rw [same]
    exact preLength

private theorem withdraw_suffix_word {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {u : SvmState} {p : Ptr}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (span : SpanValid p 9) (above : (b.slotPtr 3).toNat ≤ p.toNat) :
    u.readU64 (p + 1) = b.sPre.readU64 (p + 1) := by
  have off := span.field_noWrap (off := 1) (w := 8) (by decide)
  apply readU64_eq_of_memEqRange off.2.1
  intro x hit
  apply withdraw_suffix_frame b nd frame x
  have inside := span.inSpan_sub (off := 1) (w := 8) (by decide) hit
  unfold inSpan at inside
  omega

private theorem readKey_of_mem_eq {s t : SvmState} (same : s.mem = t.mem) (p : Ptr) :
    readPubkey s p = readPubkey t p := by
  have word (q : Ptr) : s.readU64 q = t.readU64 q :=
    readU64_eq_of_mem_eq (fun k _ => congrFun same (q + UInt64.ofNat k))
  simp only [readPubkey, word]

private theorem withdraw_context {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {initial : SvmState} {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial)
    (entry : WithdrawEntry ACC_MEM_LO initial a)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10]) :
    entry.count.toNat = metas.length ∧ (b.acct 0).owner = progId ∧ (b.acct 1).owner = progId ∧
      (b.acct 0).data.size = PvOff.size.toNat ∧ (b.acct 1).data.size = PvRecOff.size.toNat ∧
      WritableSlot b 0 ∧ WritableSlot b 1 ∧
      SpanValid a.vault.dataPtr PvOff.size ∧ SpanValid a.receipt.dataPtr PvRecOff.size ∧
      SpanValid a.receipt 240 ∧ SpanValid a.owner 88 ∧
      spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size ∧
      spansDisjoint a.receipt 240 a.owner 88 ∧ spansDisjoint a.vault 392 a.receipt 240 ∧
      spansDisjoint a.vault 392 a.owner 88 ∧ MemStackOr b.sPre initial (fun _ => False) ∧
      b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC ∧
      readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0 ∧
      SpanValid entry.slice.ptr 9 ∧ (b.slotPtr 3).toNat ≤ entry.slice.ptr.toNat := by
  have fixed := bindings
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨ev, er, eo, ed, ex, epfl, ea, em, edv, et, ep⟩ := fixed
  have initialMem : initial.mem = b.sPre.mem := by
    rw [← initialEq]
    rfl
  have hdr (i : Fin 11) := deposit_serial_header b i (nd i) initialMem
  have sizeNat (i : Fin 11) := deposit_size_nat b i (nd i)
  have parsed := (b.validInputWithCpi hCpi).parseIxOnly_valid
  change Input.parseIxOnly ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = _ at parsed
  rw [initialEq] at parsed
  have parsedEq := (SvmStep.ok.inj (parsed.symm.trans entry.parsed)).1
  have count : entry.count.toNat = metas.length := by
    have eq := congrArg Prod.fst parsedEq
    dsimp only at eq
    rw [← eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (b.validInputWithCpi hCpi).lenLt64]
    exact txAccSpecs_length c metas signers
  have pid : readPubkey initial entry.program = progId := by
    have eq := congrArg (fun r => r.2.2.2) parsedEq
    dsimp only at eq
    have ptr : entry.program = b.progIdPtr := eq.symm
    rw [ptr]
    rw [← initialEq]
    change readPubkey b.sPre b.progIdPtr = progId
    exact b.lift_progId
  have poolOwner : (b.acct 0).owner = progId := by
    have h := entry.vaultOwner
    rw [ev] at h
    exact (hdr 0).2.1.symm.trans (h.trans pid)
  have recOwner : (b.acct 1).owner = progId := by
    have h := entry.receiptOwner
    rw [er] at h
    exact (hdr 1).2.1.symm.trans (h.trans pid)
  have poolSize : (b.acct 0).data.size = PvOff.size.toNat := by
    have h := entry.vaultSize
    have head : initial.readU64 (b.slotPtr 0 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 0).data.size := (hdr 0).2.2
    rw [ev, head] at h
    exact (sizeNat 0).symm.trans (congrArg UInt64.toNat h)
  have recSize : (b.acct 1).data.size = PvRecOff.size.toNat := by
    have h := entry.receiptSize
    have head : initial.readU64 (b.slotPtr 1 + ABI.accDataLenOffset) =
        UInt64.ofNat (b.acct 1).data.size := (hdr 1).2.2
    rw [er, head] at h
    exact (sizeNat 1).symm.trans (congrArg UInt64.toNat h)
  have writable (i : Fin 11) (flag : initial.readU8 (b.slotPtr i.val + ABI.accIsWritableOffset) ≠ 0) :
      WritableSlot b i :=
    ⟨nd i, (b.slot_info (nd i)).2.2.2.2.2.2.2.2.1.mp (by
      change initial.mem _ ≠ 0 at flag
      simpa only [initialMem] using flag)⟩
  have wp := writable 0 (ev ▸ entry.vaultWritable)
  have wr := writable 1 (er ▸ entry.receiptWritable)
  have vspan : SpanValid a.vault.dataPtr PvOff.size := by
    rw [ev]
    have span : SpanValid (b.dataPtr 0) (UInt64.ofNat (b.acct 0).data.size) :=
      (b.slot_spanValid (nd 0)).1
    rw [poolSize, UInt64.ofNat_toNat] at span
    exact span
  have rspan : SpanValid a.receipt.dataPtr PvRecOff.size := by
    rw [er]
    have span : SpanValid (b.dataPtr 1) (UInt64.ofNat (b.acct 1).data.size) :=
      (b.slot_spanValid (nd 1)).1
    rw [recSize, UInt64.ofNat_toNat] at span
    exact span
  have headerSpan (i : Fin 11) : SpanValid (b.slotPtr i.val) 88 := by
    have h := b.slot_info (nd i)
    exact ⟨Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) h.1, by
      change _ + 88 < 2 ^ 64
      omega⟩
  have recFull : SpanValid a.receipt 240 := by
    rw [er]
    have h : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 < 2 ^ 64 :=
      (b.slot_info (nd 1)).2.1
    exact ⟨(headerSpan 1).1, by
      rw [recSize] at h
      change _ + 240 < 2 ^ 64
      change _ + 88 + 152 + 10240 < 2 ^ 64 at h
      omega⟩
  have ownSpan : SpanValid a.owner 88 := eo ▸ headerSpan 2
  have dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size := by
    rw [ev, er]
    exact b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1)
      (Nat.le_of_eq poolSize.symm) (Nat.le_of_eq recSize.symm)
  have recOwnDisj : spansDisjoint a.receipt 240 a.owner 88 := by
    rw [er, eo]
    have h := slotDisjoint (b := b) (i := 1) (j := 2) (by decide) (nd 1) (nd 2)
    change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 1).toNat at h
    rw [recSize] at h
    unfold spansDisjoint
    change _ + 240 ≤ _ ∨ _ + 88 ≤ _
    change _ + 88 + 152 + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at h
    omega
  have vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240 := by
    rw [ev, er]
    have h := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) (nd 0) (nd 1)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 1).toNat ∨
      (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [poolSize, recSize] at h
    unfold spansDisjoint
    change _ + 392 ≤ _ ∨ _ + 240 ≤ _
    change _ + 88 + 304 + 10240 ≤ _ ∨ _ + 88 + 152 + 10240 ≤ _ at h
    omega
  have vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88 := by
    rw [ev, eo]
    have h := slotDisjoint (b := b) (i := 0) (j := 2) (by decide) (nd 0) (nd 2)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [poolSize] at h
    unfold spansDisjoint
    change _ + 392 ≤ _ ∨ _ + 88 ≤ _
    change _ + 88 + 304 + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at h
    omega
  have initialFrame : MemStackOr b.sPre initial (fun _ => False) := by
    intro x _
    exact congrFun initialMem x
  have oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC := by
    rw [← b.sPreCpi_readU32 hCpi]
    change (serializeTxWithCpi c metas signers ix progId hCpi).readU32 (b.dataPtr 1 + PvRecOff.magic) = _
    rw [initialEq]
    change initial.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
    rw [← er]
    exact entry.receiptMagic
  have oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0 := by
    rw [← b.sPreCpi_readPubkey hCpi]
    change readPubkey (serializeTxWithCpi c metas signers ix progId hCpi) (b.dataPtr 1 + PvRecOff.vault) = _
    rw [initialEq]
    change readPubkey initial (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _
    rw [← er]
    exact entry.receiptVault.trans (ev ▸ (hdr 0).1)
  have valid := b.validInputWithCpi hCpi
  have noWrap : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have enoughSpecs : 11 ≤ b.specs.length := by
    simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
  have endNat : (afterAccsPtr ACC_MEM_LO b.specs).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs := valid.accPtr_toNat (Nat.le_refl b.specs.length)
  have slotNat := valid.accPtr_toNat (by omega : 3 ≤ b.specs.length)
  have ptrEq : entry.slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 :=
    (congrArg (fun r => r.2.2.1.ptr) parsedEq).symm
  have lenEq : entry.slice.len = UInt64.ofNat ix.size :=
    (congrArg (fun r => r.2.2.1.len) parsedEq).symm
  have ptrNat : entry.slice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [ptrEq, u64_add_toNat_noWrap (by
      change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 < 2 ^ 64
      rw [endNat]
      omega)]
    change (afterAccsPtr ACC_MEM_LO b.specs).toNat + 8 = _
    rw [endNat]
  have ixEnough : 9 ≤ ix.size := by
    have enough := UInt64.le_iff_toNat_le.mp entry.enough.2
    rw [lenEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at enough
    exact enough
  have ixSpan : SpanValid entry.slice.ptr 9 := by
    unfold SpanValid
    rw [ptrNat]
    exact ⟨by
      have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega, by
      change _ + 9 < 2 ^ 64
      omega⟩
  have ixAbove : (b.slotPtr 3).toNat ≤ entry.slice.ptr.toNat := by
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ _
    rw [slotNat, ptrNat]
    have := accOffsetNat_le_total (accs := b.specs) (by omega : 3 ≤ b.specs.length)
    omega
  exact ⟨count, poolOwner, recOwner, poolSize, recSize, wp, wr, vspan, rspan, recFull, ownSpan,
    dataDisj, recOwnDisj, vaultRecGeom, vaultOwnGeom, initialFrame, oldMagic, oldBinding, ixSpan, ixAbove⟩

private theorem withdraw_stage_readbacks {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {initial clocked queuedState valued aligned booked u : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (recFull : SpanValid a.receipt 240) (ownSpan : SpanValid a.owner 88)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (_recOwnDisj : spansDisjoint a.receipt 240 a.owner 88)
    (vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240)
    (vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88)
    (clockFrame : MemStackOr initial clocked (fun _ => False))
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame : MemStackOr queuedState valued (fun _ => False))
    (alignFrame : MemStackOr valued aligned (fun _ => False))
    (b1Frame : MemStackOr aligned booked (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (b2Frame : MemStackOr booked u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
      inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (a.owner + ABI.accLamportsOffset) 8 x)) :
    aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
      initial.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
    booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
    u.readU32 (a.vault.dataPtr + PvOff.magic) = initial.readU32 (a.vault.dataPtr + PvOff.magic) ∧
    u.readU64 (a.vault.dataPtr + PvOff.totalShares) = booked.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
    aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      initial.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
    u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
      queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) ∧
    clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
      initial.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) ∧
    clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ∧
    booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
      initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
    readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
      readPubkey initial (a.receipt.dataPtr + PvRecOff.vault) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_pres_close

private theorem withdraw_partial_binding {receipt owner : AccountView} {remaining burn : UInt64}
    {s t : SvmState} (valid : SpanValid receipt.dataPtr PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (nonzero : remaining ≠ 0) (run : pvApplyWithdrawReceipt receipt owner remaining burn s = .ok () t) :
    readPubkey t (receipt.dataPtr + PvRecOff.vault) = readPubkey s (receipt.dataPtr + PvRecOff.vault) := by
  have frame := (vault_apply_partial_effect valid room hi nonzero run).1
  exact frame.readPubkey_outside valid (by decide) (by
    intro x hit write
    have fit := valid.field_noWrap (by decide :
      PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
    have binding := valid.field_noWrap (by decide :
      PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)
    unfold inSpan at hit write
    rw [fit.1] at write
    rw [binding.1] at hit
    change _ + 8 ≤ _ ∧ _ < _ + 8 + 32 at hit
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at write
    omega)

private theorem withdraw_bookkeeping_execution {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {keys : List Pubkey} {dead : Nat} {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {slice : LeanSVM.ByteSlice} {initial clocked queuedState valued aligned booked u : SvmState}
    (b : TxSlotBundle c metas signers ix progId 11) (nd : ∀ i, b.nonDup i = true)
    (ev : a.vault = b.slotPtr 0) (er : a.receipt = b.slotPtr 1) (_eo : a.owner = b.slotPtr 2)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : (b.acct 0).data.size = PvOff.size.toNat)
    (recSize : (b.acct 1).data.size = PvRecOff.size.toNat) (wp : WritableSlot b 0) (wr : WritableSlot b 1)
    (vspan : SpanValid a.vault.dataPtr PvOff.size) (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (recFull : SpanValid a.receipt 240) (ownSpan : SpanValid a.owner 88)
    (dataDisj : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (recOwnDisj : spansDisjoint a.receipt 240 a.owner 88)
    (vaultRecGeom : spansDisjoint a.vault 392 a.receipt 240)
    (vaultOwnGeom : spansDisjoint a.vault 392 a.owner 88)
    (initialMem : initial.mem = b.sPre.mem)
    (_initialFrame : MemStackOr b.sPre initial (fun _ => False))
    (oldMagic : b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) = MAGIC_PVREC)
    (oldBinding : readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) = b.key 0)
    (initialVaultMagic : initial.readU32 (a.vault.dataPtr + PvOff.magic) = MAGIC_PVAULT)
    (clockFrame : MemStackOr initial clocked (fun _ => False))
    (queueFrame : MemStackOr clocked queuedState (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8))
    (freshFrame' : MemStackOr queuedState valued (fun _ => False))
    (alignFrame' : MemStackOr valued aligned (fun _ => False))
    (b1Frame : MemStackOr aligned booked (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (b2Frame : MemStackOr booked u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
      inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (a.owner + ABI.accLamportsOffset) 8 x))
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (queueTotal : (queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat =
      (clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares)).toNat -
        min (clocked.readU64 (slice.ptr + 1)).toNat
          (clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat)
    (covered : aligned.readU64 (slice.ptr + 1) ≤ aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares))
    (totalCovered : aligned.readU64 (slice.ptr + 1) ≤ aligned.readU64 (a.vault.dataPtr + PvOff.totalShares))
    (totalWritten : booked.readU64 (a.vault.dataPtr + PvOff.totalShares) =
      aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) - aligned.readU64 (slice.ptr + 1))
    (applyRun : pvApplyWithdrawReceipt a.receipt a.owner
      (aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) - aligned.readU64 (slice.ptr + 1))
      (aligned.readU64 (slice.ptr + 1)) booked = .ok () u)
    (burnSame : clocked.readU64 (slice.ptr + 1) = aligned.readU64 (slice.ptr + 1))
    (room : 8 ≤ booked.stackSp.toNat) (hi : booked.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    ∃ ks, VaultShareLedgerInv progId vault ks dead (commitTx c metas signers u) := by
  obtain ⟨readShares, readPending, readMagic, readTotal, initialTotal, readQueue, initialQueue,
    initialPending, initialMagic, initialBinding⟩ := withdraw_stage_readbacks vspan rspan recFull ownSpan
      dataDisj recOwnDisj vaultRecGeom vaultOwnGeom clockFrame queueFrame freshFrame' alignFrame' b1Frame b2Frame
  obtain ⟨oldReceipt, oldShares, oldPending⟩ := withdraw_entry_receipt b nd recOwner recSize oldMagic oldBinding
  have initialRead64 (p : Ptr) : initial.readU64 p = b.sPre.readU64 p :=
    readU64_eq_of_mem_eq (fun k _ => congrFun initialMem (p + UInt64.ofNat k))
  have initialRead32 (p : Ptr) : initial.readU32 p = b.sPre.readU32 p :=
    readU32_eq_of_mem_eq (fun k _ => congrFun initialMem (p + UInt64.ofNat k))
  have initialKey (p : Ptr) : readPubkey initial p = readPubkey b.sPre p := readKey_of_mem_eq initialMem p
  have beforeShares : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) := by
    have keep : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.shares) := readShares
    rw [keep, er]
    exact initialRead64 _
  have beforePending : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) := by
    have keep : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := readPending
    rw [keep, er]
    exact initialRead64 _
  by_cases tracked : b.key 0 = vault
  · have queued : booked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ≤
        aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [beforeShares, beforePending, oldShares, oldPending]
      exact inv.pending_le _ (inv.receipts.complete _ (tracked ▸ oldReceipt))
    obtain ⟨shares, pending, closed, retained⟩ := vault_receipt_burn_effect recFull ownSpan recOwnDisj
      room hi covered queued applyRun
    have fields : WithdrawLedgerFields b (aligned.readU64 (slice.ptr + 1)).toNat u := by
      refine ⟨wp, wr, poolOwner, recOwner, poolSize, recSize, oldMagic, oldBinding, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [← beforeShares]
        exact UInt64.le_iff_toNat_le.mp covered
      · change u.readU32 (AccountView.dataPtr (b.slotPtr 0) + PvOff.magic) = MAGIC_PVAULT
        rw [← ev]
        have h := initialVaultMagic
        have keep : u.readU32 (a.vault.dataPtr + PvOff.magic) =
        initial.readU32 (a.vault.dataPtr + PvOff.magic) := readMagic
        exact keep.trans h
      · change (u.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.totalShares)).toNat = _
        rw [← ev]
        have keep : u.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        booked.readU64 (a.vault.dataPtr + PvOff.totalShares) := readTotal
        have before : aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) =
            b.sPre.readU64 (b.dataPtr 0 + PvOff.totalShares) := by
          have eq : aligned.readU64 (a.vault.dataPtr + PvOff.totalShares) =
        initial.readU64 (a.vault.dataPtr + PvOff.totalShares) := initialTotal
          rw [eq, ev]
          exact initialRead64 _
        rw [keep, totalWritten, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp totalCovered), before]
      · change (u.readU64 (AccountView.dataPtr (b.slotPtr 0) + PvOff.totalPendingShares)).toNat = _
        rw [← ev]
        have keep : u.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
        queuedState.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) := readQueue
        have poolBefore : clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
            b.sPre.readU64 (b.dataPtr 0 + PvOff.totalPendingShares) := by
          have eq : clocked.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) =
        initial.readU64 (a.vault.dataPtr + PvOff.totalPendingShares) := initialQueue
          rw [eq, ev]
          exact initialRead64 _
        have pendingBefore : clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
            b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares) := by
          have eq : clocked.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        initial.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) := initialPending
          rw [eq, er]
          exact initialRead64 _
        rw [keep, queueTotal, poolBefore, pendingBefore, burnSame]
      · rw [beforeShares, er] at shares
        exact shares
      · rw [beforePending, er] at pending
        exact pending
      · intro nonzero
        have ne : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) ≠
            aligned.readU64 (slice.ptr + 1) := by
          intro eq
          rw [← beforeShares, eq, Nat.sub_self] at nonzero
          exact nonzero rfl
        have remaining : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) -
            aligned.readU64 (slice.ptr + 1) ≠ 0 := by
          intro zero
          apply ne
          apply UInt64.toNat_inj.mp
          have sub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
          have zeroNat := congrArg UInt64.toNat zero
          rw [sub] at zeroNat
          have le := UInt64.le_iff_toNat_le.mp covered
          change _ - _ = 0 at zeroNat
          omega
        have keepBinding := withdraw_partial_binding rspan room hi remaining applyRun
        refine ⟨?_, ?_⟩
        · change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
          rw [← er, retained ne]
          have before : booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
              b.sPre.readU32 (b.dataPtr 1 + PvRecOff.magic) := by
            have eq : booked.readU32 (a.receipt.dataPtr + PvRecOff.magic) =
        initial.readU32 (a.receipt.dataPtr + PvRecOff.magic) := initialMagic
            rw [eq, er]
            exact initialRead32 _
          exact before.trans oldMagic
        · change readPubkey u (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _
          rw [← er, keepBinding]
          have before : readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
              readPubkey b.sPre (b.dataPtr 1 + PvRecOff.vault) := by
            have eq : readPubkey booked (a.receipt.dataPtr + PvRecOff.vault) =
        readPubkey initial (a.receipt.dataPtr + PvRecOff.vault) := initialBinding
            rw [eq, er]
            exact initialKey _
          exact before.trans oldBinding
      · intro empty
        have eq : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) =
            aligned.readU64 (slice.ptr + 1) := by
          apply UInt64.toNat_inj.mp
          rw [← beforeShares] at empty
          have le := UInt64.le_iff_toNat_le.mp covered
          omega
        change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
        rw [← er]
        exact closed eq
    exact withdraw_bookkeeping_preserves b nd inv fields frame
  · have headers := (withdraw_pre_cpi_facts b nd frame).1
    have pool := readback_of_fields wp (headers 0).1 (headers 0).2
    have recRead := readback_of_fields wr (headers 1).1 (headers 1).2
    have postKey : byteArrayReadPubkey ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
        PvRecOff.vault.toNat = readPubkey u (b.dataPtr 1 + PvRecOff.vault) := by
      rw [recRead.data_eq, byteArrayReadPubkey_readByteArray _ _ _ _ (by
        rw [recSize]
        decide) (by
        have := recRead.span_valid.2
        omega), UInt64.ofNat_toNat]
      rfl
    have postMagic : byteArrayReadU32 ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
        PvRecOff.magic.toNat = u.readU32 (b.dataPtr 1 + PvRecOff.magic) := by
      rw [recRead.data_eq, byteArrayReadU32_readByteArray _ _ _ _ (by
        rw [recSize]
        decide) (by
        have := recRead.span_valid.2
        omega), UInt64.ofNat_toNat]
      rfl
    have postRec : ¬ VaultRecBound progId vault (commitTx c metas signers u) (b.key 1) := by
      by_cases empty : aligned.readU64 (a.receipt.dataPtr + PvRecOff.shares) -
          aligned.readU64 (slice.ptr + 1) = 0
      · rw [empty] at applyRun
        have closed := (vault_apply_full_effect recFull ownSpan recOwnDisj applyRun).2.1
        apply vault_closed_not_receipt
        change byteArrayReadU32 _ PvRecOff.magic.toNat = _
        rw [postMagic]
        change u.readU32 (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.magic) = _
        rw [← er]
        exact closed
      · have keepBinding := withdraw_partial_binding rspan room hi empty applyRun
        have binding : readPubkey u (a.receipt.dataPtr + PvRecOff.vault) = b.key 0 := by
          rw [keepBinding, initialBinding, er, initialKey]
          exact oldBinding
        rintro ⟨a', lookup, _, _, _, bound⟩
        have postBound : byteArrayReadPubkey ((commitTx c metas signers u).acctOrEmpty (b.key 1)).data
            PvRecOff.vault.toNat = vault := by
          rw [AgaveAuto.acctOrEmpty_eq_of_lookup lookup]
          exact bound
        rw [postKey] at postBound
        change readPubkey u (AccountView.dataPtr (b.slotPtr 1) + PvRecOff.vault) = _ at postBound
        rw [← er, binding] at postBound
        exact tracked postBound
    refine ⟨keys, withdraw_untracked_frame inv (withdraw_pre_cpi_facts b nd frame).2 tracked oldReceipt
      (Nat.le_of_eq poolSize.symm) ?_ postRec⟩
    rw [pool.data_size_eq, poolSize]
    exact Nat.le_refl _

/-- A successful serialized withdrawal preserves the receipt ledger and exact dead shares. -/
theorem withdraw_handler_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (run : handleWithdrawVault ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () t)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  generalize initialEq : serializeTxWithCpi c metas signers ix progId hCpi = initial at run
  obtain ⟨a, entry, slot, clocked, clockRun, navRun⟩ := vault_withdraw_entry run
  have entryTx := entry
  rw [← initialEq] at entryTx
  obtain ⟨b, nd, bindings⟩ := withdraw_bundle bounds entryTx
  have fixed := bindings
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨ev, er, eo, ed, ex, epfl, ea, em, edv, et, ep⟩ := fixed
  obtain ⟨count, poolOwner, recOwner, poolSize, recSize, wp, wr, vspan, rspan, recFull, ownSpan,
    dataDisj, recOwnDisj, vaultRecGeom, vaultOwnGeom, initialFrame, oldMagic, oldBinding, ixSpan, ixAbove⟩ :=
    withdraw_context b nd initialEq entry bindings
  obtain ⟨oldReceipt, oldShares, oldPending⟩ := withdraw_entry_receipt b nd recOwner recSize oldMagic oldBinding
  have room0 : 10000 ≤ initial.stackSp.toNat := by
    rw [← initialEq]
    change 10000 ≤ STACK_MEM_HI.toNat
    decide
  have hi0 : initial.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [← initialEq]
    exact Nat.le_refl _
  obtain ⟨clockFrame, clockStack, clockCfg⟩ := withdraw_clock_execution (by omega) hi0 clockRun
  change MemStackOr initial clocked (fun _ => False) at clockFrame
  have clockLow := clockStack.1
  have clockHi := clockStack.2
  obtain ⟨mk, ctx, cap, nav, nm, queuedState, valued, aligned, queueFrame, queueTotal, fresh,
    freshFrame, freshStack, alignFrame, alignStack, spot, b1Run, fitCount, cursor,
    pflLength, alignCfg, queueHi⟩ := withdraw_nav_execution vspan
      (by
        rw [count]
        exact b.hLen) (by
        rw [count]
        exact bounds.1) (by omega) (by omega) navRun
  have alignLo := alignStack.1
  have alignHi := alignStack.2
  have freshHi := freshStack.2
  have freshFrame' := freshFrame.to_memStackOr (Nat.le_trans queueHi (by omega))
  have alignFrame' := alignFrame.to_memStackOr (by omega)
  obtain ⟨payout, booked, b1Frame, b1Stack, covered, totalCovered, totalWritten, b2Run, b1Cfg⟩ :=
    withdraw_b1_execution_config vspan rspan dataDisj (by omega) (by omega) b1Run
  have b1Lo := b1Stack.1
  have b1Hi := b1Stack.2
  rw [Percolator.Verify.TypedVaultWithdrawExists.hwB2] at b2Run
  obtain ⟨_, u, applyRun, cpiRun⟩ := (bind_ok_iff ..).mp b2Run
  have b2Frame := withdraw_receipt_frame_shared recFull ownSpan recOwnDisj (by omega) (by omega) applyRun
  obtain ⟨plainB2, b2Stack⟩ := Percolator.Verify.TypedVaultWithdrawExists.app_pl
    a.receipt a.owner _ _ booked () u (by omega) applyRun
  have b2Cfg : DepositCfg booked u := by
    obtain ⟨mem, stackPtr, rfl⟩ := plainB2
    exact ⟨rfl, rfl⟩
  have b2Lo := b2Stack.1
  have b2Hi := b2Stack.2
  have dirty (i : Fin 11) (member : i ∈ ([0, 1] : List (Fin 11))) (off len : UInt64)
      (fit : off.toNat + len.toNat ≤ (b.acct i).data.size) {x : Ptr}
      (hit : inSpan (b.dataPtr i.val + off) len x) : withdrawFootprint b x :=
    Or.inl (in_dirtyData member (nd i) fit hit)
  have queueWide : MemStackOr clocked queuedState (withdrawFootprint b) := by
    apply queueFrame.weaken
    intro x hit
    rw [ev] at hit
    exact dirty 0 (by simp) PvOff.totalPendingShares 8 (by
      rw [poolSize]
      decide) hit
  have b1Wide : MemStackOr aligned booked (withdrawFootprint b) := by
    apply b1Frame.weaken
    intro x hit
    rcases hit with total | accrual
    · rw [ev] at total
      exact dirty 0 (by simp) PvOff.totalShares 8 (by
        rw [poolSize]
        decide) total
    · rw [er] at accrual
      exact dirty 1 (by simp) PvRecOff.cumShareSlots 16 (by
        rw [recSize]
        decide) accrual
  have b2Wide : MemStackOr booked u (withdrawFootprint b) := by
    apply b2Frame.weaken
    intro x hit
    rcases hit with data | rent | refund
    · rw [er] at data
      change inSpan (b.dataPtr 1) PvRecOff.size x at data
      have hit : inSpan (b.dataPtr 1 + 0) PvRecOff.size x := by
        simpa only [u64_add_0] using data
      exact dirty 1 (by simp) 0 PvRecOff.size (by
        rw [recSize]
        decide) hit
    · exact Or.inr (Or.inl (er ▸ rent))
    · exact Or.inr (Or.inr (eo ▸ refund))
  have falseWide {s v : SvmState} (f : MemStackOr s v (fun _ => False)) :
      MemStackOr s v (withdrawFootprint b) := f.weaken (fun _ impossible => impossible.elim)
  have frame : MemStackOr b.sPre u (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same
      (queueWide.trans_same ((falseWide freshFrame').trans_same
        ((falseWide alignFrame').trans_same (b1Wide.trans_same b2Wide)))))
  have prefixFrame : MemStackOr b.sPre aligned (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same
      (queueWide.trans_same ((falseWide freshFrame').trans_same (falseWide alignFrame'))))
  have clockWide : MemStackOr b.sPre clocked (withdrawFootprint b) :=
    (falseWide initialFrame).trans_same (falseWide clockFrame)
  have burnSame : clocked.readU64 (entry.slice.ptr + 1) = aligned.readU64 (entry.slice.ptr + 1) :=
    (withdraw_suffix_word b nd clockWide ixSpan ixAbove).trans
      (withdraw_suffix_word b nd prefixFrame ixSpan ixAbove).symm
  have initialMem : initial.mem = b.sPre.mem := by
    rw [← initialEq]
    rfl
  have bookkeeping := withdraw_bookkeeping_execution b nd ev er eo inv poolOwner recOwner poolSize recSize
    wp wr vspan rspan recFull ownSpan dataDisj recOwnDisj vaultRecGeom vaultOwnGeom initialMem initialFrame
    oldMagic oldBinding entry.vaultMagic clockFrame queueFrame freshFrame' alignFrame' b1Frame b2Frame frame
    queueTotal covered totalCovered totalWritten applyRun burnSame (by omega) (by omega)
  obtain ⟨ks, ledger⟩ := bookkeeping
  by_cases positive : payout > 0
  · have room : 1265 ≤ u.stackSp.toNat := by omega
    have hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    have pendingWide {w : SvmState}
        (f : MemStackOr clocked w (inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8)) :
        MemStackOr b.sPre w (withdrawFootprint b) := by
      have wide : MemStackOr clocked w (withdrawFootprint b) := by
        apply f.weaken
        intro x hit
        rw [ev] at hit
        exact dirty 0 (by simp) PvOff.totalPendingShares 8 (by
          rw [poolSize]
          decide) hit
      exact (falseWide initialFrame).trans_same ((falseWide clockFrame).trans_same wide)
    have trailEq : 0 < nm → mk = b.slotPtr 11 := by
      intro pos
      obtain ⟨w, wFrame, step⟩ := cursor pos
      have headers := withdraw_suffix_headers b hCpi nd (pendingWide wFrame)
      have current := (headers 10 (by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        omega) (by decide)).2
      rw [ep, current] at step
      exact (SvmStep.ok.inj step).1.symm
    obtain ⟨trailing, trails, trailLength, trailPath, trailSlots⟩ :=
      withdraw_trail_checked (hCpi := hCpi) b nd bindings frame (by
        rw [count] at fitCount
        exact fitCount) trailEq room hi positive cpiRun
    have pflSize : (b.acct 5).data.size ≠ 165 := by
      obtain ⟨w, wFrame, size⟩ := pflLength
      have fields := ((withdraw_pre_cpi_facts b nd (pendingWide wFrame)).1 5).2
      have hdr : (w.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
          (b.acct 5).data.size := fields
      rw [epfl] at size
      rw [size] at hdr
      intro bad
      rw [bad] at hdr
      exact (by decide : PflOff.size.toNat ≠ 165) hdr
    have handler0 : initial.cpiHandler = hCpi := by
      rw [← initialEq]
      rfl
    have linked0 : initial.linkedCalleeProgs = [] := by
      rw [← initialEq]
      rfl
    have handler : u.cpiHandler = hCpi :=
      b2Cfg.1.trans (b1Cfg.1.trans (alignCfg.1.trans (clockCfg.1.trans handler0)))
    have unlinked : u.linkedCalleeProgs = [] :=
      b2Cfg.2.trans (b1Cfg.2.trans (alignCfg.2.trans (clockCfg.2.trans linked0)))
    exact withdraw_payment_preserves b nd bindings handler unlinked room hi trailing trailLength
      trailPath trailSlots (withdraw_original_lengths b nd frame) pflSize env ledger frame positive cpiRun
  · have zero : payout = 0 := UInt64.toNat_inj.mp (by
      have bound := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
      change payout.toNat ≤ 0 at bound
      change payout.toNat = 0
      omega)
    rw [zero] at cpiRun
    obtain rfl := vault_withdraw_zero_cpi_state cpiRun
    exact ⟨ks, ledger⟩

/-- Rollback and successful commit both preserve the exact withdrawal dead-share contribution. -/
theorem vault_compiled_withdraw_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3)
    (inv : VaultShareLedgerInv progId vault keys dead c) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead
      (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi) := by
  apply vault_compiled_withdraw_preserves_of_success bounds nonempty opcode inv
  intro post run
  exact withdraw_handler_preserves bounds env run inv

/-- A changed dead contribution is possible only at zero supply, and reserves at least 1000 shares. -/
def VaultDeadEvolution (vault : Pubkey) (c : Chain) (dead dead' : Nat) : Prop :=
  dead' = dead ∨ (vaultTotalShares c vault = 0 ∧ dead = 0 ∧ 1000 ≤ dead')

private theorem dead_evolution_of_stable {progId vault : Pubkey} {c c' : Chain}
    {keys keys' : List Pubkey} {dead dead' : Nat}
    (before : VaultShareLedgerInv progId vault keys dead c)
    (after : VaultShareLedgerInv progId vault keys' dead' c')
    (stable : dead = 0 ∨ dead' = dead) : VaultDeadEvolution vault c dead dead' := by
  rcases stable with zero | fixed
  · by_cases same : dead' = dead
    · exact Or.inl same
    · have supply : vaultTotalShares c vault = 0 := by
        rcases before.phase with virgin | funded
        · exact virgin.2
        · change 1000 ≤ dead at funded
          omega
      have reserve : 1000 ≤ dead' := by
        rcases after.phase with virgin | funded
        · exact False.elim (same (virgin.1.trans zero.symm))
        · exact funded
      exact Or.inr ⟨supply, zero, reserve⟩
  · exact Or.inl fixed

private theorem dead_evolution_trans {progId vault : Pubkey} {c0 c1 c2 : Chain}
    {keys0 keys2 : List Pubkey} {dead0 dead1 dead2 : Nat}
    (before : VaultShareLedgerInv progId vault keys0 dead0 c0)
    (after : VaultShareLedgerInv progId vault keys2 dead2 c2)
    (first : VaultDeadEvolution vault c0 dead0 dead1)
    (second : VaultDeadEvolution vault c1 dead1 dead2) : VaultDeadEvolution vault c0 dead0 dead2 := by
  apply dead_evolution_of_stable before after
  have f : dead0 = 0 ∨ dead1 = dead0 := first.elim Or.inr (fun h => Or.inl h.2.1)
  have s : dead1 = 0 ∨ dead2 = dead1 := second.elim Or.inr (fun h => Or.inl h.2.1)
  exact dead_stability_trans f s

private theorem liquidity_ix_nonempty {ix : ByteArray} {op : UInt8}
    (positive : op ≠ 0) (opcode : byteArrayRead ix 0 = op) : 0 < ix.size := by
  by_cases nonempty : 0 < ix.size
  · exact nonempty
  · have size : ix.size = 0 := by omega
    have bytes := ByteArray.size_eq_zero_iff.mp size
    rw [bytes] at opcode
    exact False.elim (positive opcode.symm)

/-- Every step of the relation (opcodes 0 to 8, external instruction, account frame) preserves the exact
    ledger equations. Op 9 is excluded by the `noSettle` field of the step relation (Issue #194). -/
theorem vault_compiled_step_preserves {progId vault : Pubkey} {c0 c1 : Chain}
    {keys : List Pubkey} {dead : Nat}
    (step : TypedShareLedgerVaultWithdrawFinal.VaultCompiledStepNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c1 ∧
      vaultPendingSum c1 keys' = vaultTotalPendingShares c1 vault ∧
      VaultDeadEvolution vault c0 dead dead' := by
  cases step with
  | execute metas signers ix hCpi bounds env noSettle =>
    by_cases deposit : byteArrayRead ix 0 = 2
    · obtain ⟨ks, d, ledger, stable, _, _⟩ := vault_compiled_deposit_preserves bounds env.1
        (liquidity_ix_nonempty (by decide) deposit) deposit inv
      exact ⟨ks, d, ledger, ledger.totalPendingShares_eq.symm, dead_evolution_of_stable inv ledger stable⟩
    · by_cases withdraw : byteArrayRead ix 0 = 3
      · obtain ⟨ks, ledger⟩ := vault_compiled_withdraw_preserves bounds env
          (liquidity_ix_nonempty (by decide) withdraw) withdraw inv
        exact ⟨ks, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
      · have ledger := vault_compiled_nonliquidity_preserves bounds env ⟨deposit, withdraw, noSettle⟩ inv
        exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
  | external ext different isOffCurve isProgPda allowedSigners run =>
    have ledger := vault_external_preserves different run inv
    exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩
  | frame accounts =>
    have ledger := vault_frame_preserves accounts inv
    exact ⟨keys, dead, ledger, ledger.totalPendingShares_eq.symm, Or.inl rfl⟩

/-- Arbitrary compiled traces preserve the ledger, pending equation and post-bootstrap dead shares. -/
theorem vault_compiled_trace_preserves_ledger {progId vault : Pubkey} {c0 c1 : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : TypedShareLedgerVaultWithdrawFinal.VaultCompiledTraceNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0) :
    ∃ keys' dead', VaultShareLedgerInv progId vault keys' dead' c1 ∧
      vaultPendingSum c1 keys' = vaultTotalPendingShares c1 vault ∧
      VaultDeadEvolution vault c0 dead dead' := by
  induction trace with
  | refl => exact ⟨keys, dead, inv, inv.totalPendingShares_eq.symm, Or.inl rfl⟩
  | snoc path step ih =>
    obtain ⟨ks, d, before, _, first⟩ := ih
    obtain ⟨ks', d', after, pending, second⟩ := vault_compiled_step_preserves step before
    exact ⟨ks', d', after, pending, dead_evolution_trans inv after first second⟩

/-- Positive initial supply fixes the exact same dead contribution at every reachable chain. -/
theorem vault_compiled_trace_bootstrapped_dead_immutable {progId vault : Pubkey} {c0 c1 : Chain}
    {keys : List Pubkey} {dead : Nat}
    (trace : TypedShareLedgerVaultWithdrawFinal.VaultCompiledTraceNoSelf progId c0 c1)
    (inv : VaultShareLedgerInv progId vault keys dead c0)
    (bootstrapped : 0 < vaultTotalShares c0 vault) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead c1 := by
  obtain ⟨ks, d, ledger, _, evolution⟩ := vault_compiled_trace_preserves_ledger trace inv
  rcases evolution with fixed | virgin
  · exact ⟨ks, fixed ▸ ledger⟩
  · exact False.elim (by omega)

end Percolator.Verify.TypedShareLedgerVaultTrace

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultTrace."
