/-
  Percolator.Insurance.Proofs.InsuranceCpiFrames
  Op 1 (`Deposit`) direct-mode CPI slot-preservation & account-metadata frame (`op1_slot_frame`),
  using `InsuranceFrameKit` + `InsuranceOp1Rec` + `InsuranceDeposit`.
-/
import Percolator.Insurance.Proofs.InsuranceOp1Rec

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.CPI LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

/-! ### `op1_slot_frame` (`Op 1 Deposit`) -/

/-- For any passing `Op 1 Deposit` (`runInsCpi`, `insCpiOk = true`):
    1. `pool` commits with `owner = pid`, unchanged `data.size`, and `magic = MAGIC_INS_POOL`.
    2. `receipt` commits with `owner = pid`, `data.size = InsRecOff.size.toNat`,
       `magic = MAGIC_INS_RECPT`, `pool = pool.key`, and no-wrap share addition
       `(if r0.magic = 0 then 0 else r0.shares).toNat ≤ r'.shares.toNat`.
    3. When `pid ≠ core.key`, every other account `k ∉ {pool.key, receipt.key}` preserves live
       `pid`-owned bytes (for ANY `cpi`) and preserves non-`pid` ownership (under `CpiNoForgePid`). -/
theorem op1_slot_frame {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hLive : InsLive c ms) (hPidNz : pid ≠ Pubkey.zero)
    (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hOk : insCpiOk c pid ms sg ix cpi = true) :
    ∃ pool receipt owner dex mkt srcTok mint vault tok core rest p' r',
      ms = pool :: receipt :: owner :: dex :: mkt :: srcTok :: mint :: vault :: tok :: core :: rest ∧
      let r0 := InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data
      (runInsCpi c pid ms sg ix cpi).accts pool.key = some p' ∧
      (runInsCpi c pid ms sg ix cpi).accts receipt.key = some r' ∧
      p'.owner = pid ∧ p'.data.size = (c.acctOrEmpty pool.key).data.size ∧
      (InsPoolView.readBytes p'.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes p'.data).core = core.key ∧
      r'.owner = pid ∧ r'.data.size = InsRecOff.size.toNat ∧
      (InsReceiptView.readBytes r'.data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes r'.data).pool = pool.key ∧
      (if r0.magic = 0 then 0 else r0.shares).toNat ≤
        (InsReceiptView.readBytes r'.data).shares.toNat ∧
      (pid ≠ core.key → ∀ k, k ≠ pool.key → k ≠ receipt.key →
        (∀ a, c.accts k = some a → a.owner = pid → a.lamports ≠ 0 →
          ∃ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' ∧
            a'.owner = pid ∧ a'.data = a.data) ∧
        (CpiNoForgePid pid cpi → (∀ a, c.accts k = some a → a.owner ≠ pid) →
          ∀ a', (runInsCpi c pid ms sg ix cpi).accts k = some a' → a'.owner ≠ pid)) := by
  obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh,
    p', r', hMsEq, _, _, _, ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, _, _, _⟩,
    _, _, _, _, _, _, _, hRecOwn, hRecSz, _, hExistRec, _, _, hP'Eq, hR'Eq, _, hR'Sh⟩ :=
    deposit_zero_dilution_and_books c pid ms sg ix cpi S hLive hIx hOp hOk
  have h10 : 10 ≤ ms.length := by
    rw [hMsEq]
    simp
  have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
  have hK1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
  have hK9 : (ms[9]'(by omega)).key = core.key := by simp [hMsEq]
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hStepEx : ∃ sPost, InsuranceModule.dispatch ACC_MEM_LO s0 = .ok () sPost := by
    unfold insCpiOk Contract.succeeded at hOk
    cases hD : InsuranceModule.dispatch ACC_MEM_LO s0 with
    | err _ _ =>
      rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
        InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hD] at hOk
      cases hOk
    | ok u sPost =>
      cases u
      exact ⟨sPost, rfl⟩
  obtain ⟨sPost, hDisp⟩ := hStepEx
  have hRunEq : runInsCpi c pid ms sg ix cpi = commitTx c ms sg sPost := by
    unfold runInsCpi executeChainTxnWithCpi
    dsimp only
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
      .ok () sPost from hDisp]
  have hvC := S.bounds.valid_input_withCpi pid cpi
  have hOp1 : InsuranceModule.dispatch ACC_MEM_LO s0 = handleDeposit ACC_MEM_LO s0 := by
    have hIxLt64 : ix.size < 2 ^ 64 := by
      have := S.bounds.2.2
      omega
    have hGe1 : decide (UInt64.ofNat ix.size ≥ 1) = true := by
      apply decide_eq_true
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hIxLt64]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      omega
    unfold InsuranceModule.dispatch
    rw [CheckedDispatch.bind_ok hvC.parseIxOnly_valid]
    dsimp only
    have hReq : SolanaM.require (UInt64.ofNat ix.size >= 1) Err.invalidInstructionData s0 =
        .ok () s0 := by
      unfold SolanaM.require
      rw [hGe1]
      rfl
    rw [CheckedDispatch.bind_ok hReq]
    have hByte : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 1 := by
      have hB := S.ixByte 0 hIx
      have h0 : (serializeTx c ms sg ix pid).readU8
          (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = byteArrayRead ix 0 := by
        simpa only [TxBuilderAuto.ixSlice, TxSlotBundle.specs, TxSlotBundle.sPre,
          UInt64.toNat_zero] using hB
      exact h0.trans hOp
    have hLd : loadU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8) 0 s0 = .ok 1 s0 := by
      show SvmStep.ok (s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0)) s0 =
        .ok 1 s0
      rw [hByte]
    rw [CheckedDispatch.bind_ok hLd]
    rfl
  rw [hOp1] at hDisp
  unfold handleDeposit at hDisp
  obtain ⟨kind, sK, hPeek, hDepK⟩ := (bind_ok_iff ..).mp hDisp
  have hsK := ro_peekPoolKind _ _ _ _ hPeek
  subst hsK
  have hS0Mem : s0.mem = S.slots.sPre.mem := rfl
  have hCoreKey0 : memReadPubkey s0.mem (AccountView.keyPtr (S.slots.slotPtr 9)) = core.key := by
    rw [hS0Mem]
    have hF := (S.facts 9 (by omega)).key
    have hK9' : S.slots.key ⟨9, by omega⟩ = core.key := by
      unfold TxSlotBundle.key TxSlotBundle.accMeta
      exact hK9
    rw [hK9'] at hF
    exact hF
  unfold handleDepositK at hDepK
  rw [CheckedDispatch.bind_ok hvC.parseIxOnly_valid] at hDepK
  dsimp only at hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  have hNext (j : Nat) (hj : j + 1 < ms.length) :
      AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (j + 1)) s0 :=
    hvC.nextCursor_at (by
      rw [txAccSpecs_length]
      omega)
  rw [CheckedDispatch.bind_ok (hNext 0 (by omega)),
    CheckedDispatch.bind_ok (hNext 1 (by omega)),
    CheckedDispatch.bind_ok (hNext 2 (by omega)),
    CheckedDispatch.bind_ok (hNext 3 (by omega)),
    CheckedDispatch.bind_ok (hNext 4 (by omega)),
    CheckedDispatch.bind_ok (hNext 5 (by omega)),
    CheckedDispatch.bind_ok (hNext 6 (by omega)),
    CheckedDispatch.bind_ok (hNext 7 (by omega)),
    CheckedDispatch.bind_ok (hNext 8 (by omega))] at hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireNonDup _ _) hDepK
  obtain ⟨wPool, hWPool, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, hReqW0, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨wRec, hWRec, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, hReqW1, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_isSigner _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_isWritable _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_checkInsPool _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_checkTokenOr2022 _ _) hDepK
  obtain ⟨amount, _, hDepK⟩ := ro_peel (ro_loadU64 _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  have hPeelMin : ∀ {P : Prop} [Decidable P] {p off : UInt64} {k : UInt64 → SolanaM Unit},
      (if P then (loadU64 p off >>= k) else k 0) s0 = .ok () sPost →
      ∃ v : UInt64, k v s0 = .ok () sPost := by
    intro P _ p off k h
    split at h
    · obtain ⟨v, _, h'⟩ := ro_peel (ro_loadU64 _ _) h
      exact ⟨v, h'⟩
    · exact ⟨0, h⟩
  obtain ⟨_, hDepK⟩ := hPeelMin hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_dataLen _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_loadU32 _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_requireMarketId _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_loadU8 _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨nav, _, hDepK⟩ := ro_peel (ro_depositNav _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_pubkeyEq _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_dataLen _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_loadU64 _ _) hDepK
  have hPeelPair : ∀ {b : Bool} {a1 b1 : SolanaM Unit} {a2 b2 : SolanaM UInt64}
      {b3 : UInt64 → SolanaM Unit} {b4 : UInt64 → SolanaM UInt64} {f : UInt64 → UInt64 × UInt64}
      {k : UInt64 × UInt64 → SolanaM Unit},
      ReadOnly a1 → ReadOnly a2 → ReadOnly b1 → ReadOnly b2 →
      (∀ y, ReadOnly (b3 y)) → (∀ y, ReadOnly (b4 y)) →
      (if b = true then (a1 >>= fun _ => a2 >>= fun x => pure (f x) >>= k)
       else (b1 >>= fun _ => b2 >>= fun y => b3 y >>= fun _ => b4 y >>= fun z => pure (y, z) >>= k))
        s0 = .ok () sPost →
      ∃ p : UInt64 × UInt64, k p s0 = .ok () sPost := by
    intro b a1 b1 a2 b2 b3 b4 f k ha1 ha2 hb1 hb2 hb3 hb4 h
    split at h
    · obtain ⟨_, _, h⟩ := ro_peel ha1 h
      obtain ⟨x, _, h⟩ := ro_peel ha2 h
      obtain ⟨p, _, h⟩ := ro_peel (ro_pure _) h
      exact ⟨p, h⟩
    · obtain ⟨_, _, h⟩ := ro_peel hb1 h
      obtain ⟨y, _, h⟩ := ro_peel hb2 h
      obtain ⟨_, _, h⟩ := ro_peel (hb3 y) h
      obtain ⟨z, _, h⟩ := ro_peel (hb4 y) h
      obtain ⟨p, _, h⟩ := ro_peel (ro_pure _) h
      exact ⟨p, h⟩
  obtain ⟨⟨m, nt⟩, hDepK⟩ := hPeelPair
    (ro_require _ _) (ro_checkedAdd64 _ _) (ro_require _ _) (ro_depositMintShares _ _ _ _ _)
    (fun _ => ro_require _ _) (fun _ => ro_checkedAdd64 _ _) hDepK
  obtain ⟨_, _, hDepK⟩ := ro_peel (ro_require _ _) hDepK
  obtain ⟨rMagic, hRM, hBody⟩ := ro_peel (ro_loadU32 _ _) hDepK
  obtain ⟨hRMEq, _⟩ := SvmStep.ok.inj hRM
  change s0.readU32 (S.slots.dataPtr 1 + InsRecOff.magic) = rMagic at hRMEq
  have hWrOf (j : Fin ms.length) (b : Bool)
      (hL : AccountView.isWritable (S.slots.slotPtr j.val) s0 = .ok b s0)
      (hReq : SolanaM.require b Err.invalidAccountData s0 = .ok () s0) :
      metaIsWritable ms (ms[j.val]'j.isLt).key = true := by
    have hbT : b = true := by
      unfold SolanaM.require at hReq
      cases b with
      | false => cases hReq
      | true => rfl
    subst hbT
    unfold AccountView.isWritable at hL
    obtain ⟨w, s', hW, hP⟩ := (bind_ok_iff ..).mp hL
    obtain ⟨hWVal, rfl⟩ := SvmStep.ok.inj hW
    obtain ⟨hBne, _⟩ := SvmStep.ok.inj hP
    have hNe : w ≠ 0 := by
      intro h0
      rw [h0] at hBne
      cases hBne
    have hF := (S.facts j.val j.isLt).writable
    have hS0 : s0.readU8 (S.slots.slotPtr j.val + ABI.accIsWritableOffset) =
        S.slots.sPre.readU8 (S.slots.slotPtr j.val + ABI.accIsWritableOffset) := rfl
    change s0.readU8 (S.slots.slotPtr j.val + ABI.accIsWritableOffset) = w at hWVal
    rw [← hWVal, hS0] at hNe
    exact hF.mp hNe
  have hWr0 : metaIsWritable ms (ms[0]'(by omega)).key = true := hWrOf ⟨0, by omega⟩ wPool hWPool hReqW0
  have hWr1 : metaIsWritable ms (ms[1]'(by omega)).key = true := hWrOf ⟨1, by omega⟩ wRec hWRec hReqW1
  have hRecSz1 : (S.slots.acct ⟨1, by omega⟩).data.size = InsRecOff.size.toNat := by
    have hA : S.slots.acct ⟨1, by omega⟩ = c.acctOrEmpty receipt.key := congrArg c.acctOrEmpty hK1
    rw [hA]
    exact hRecSz
  have hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
    have hA : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key := congrArg c.acctOrEmpty hK0
    rw [hA]
    exact hPoolSz
  have hInf0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).2.1
  have hInf1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).2.1
  dsimp only at hInf0 hInf1
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD0NW : (S.slots.dataPtr 0).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  have hD1NW : (S.slots.dataPtr 1).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_toNat_noWrap (by omega)
  -- Peel `if rMagic == 0` branch
  have hPeelRec : ∀ {b : Bool} {a1 : SolanaM Bool} {a2 : Bool → SolanaM Unit}
      {a3 a4 a5 a6 : SolanaM Unit} {b1 : SolanaM Unit} {b2 : SolanaM Bool}
      {b3 : Bool → SolanaM Unit} {b4 : SolanaM Bool} {b5 : Bool → SolanaM Unit}
      {k : SolanaM Unit},
      (if b = true then
        (a1 >>= fun x => a2 x >>= fun _ => a3 >>= fun _ => a4 >>= fun _ => a5 >>= fun _ => a6 >>= fun _ => k)
      else
        (b1 >>= fun _ => b2 >>= fun y => b3 y >>= fun _ => b4 >>= fun z => b5 z >>= fun _ => k)) s0 = .ok () sPost →
      ∃ sRec, (if b = true then
        (a1 >>= fun x => a2 x >>= fun _ => a3 >>= fun _ => a4 >>= fun _ => a5 >>= fun _ => a6)
      else
        (b1 >>= fun _ => b2 >>= fun y => b3 y >>= fun _ => b4 >>= fun z => b5 z)) s0 = .ok () sRec ∧
      k sRec = .ok () sPost := by
    intro b a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 k h
    split at h
    · rename_i hT
      obtain ⟨x, u1, h1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, u2, h2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, u3, h3, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, u4, h4, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, u5, h5, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, sRec, h6, hk⟩ := (bind_ok_iff ..).mp h
      refine ⟨sRec, ?_, hk⟩
      rw [ite_eq_left hT]
      exact (bind_ok_iff ..).mpr ⟨x, u1, h1, (bind_ok_iff ..).mpr ⟨(), u2, h2,
        (bind_ok_iff ..).mpr ⟨(), u3, h3, (bind_ok_iff ..).mpr ⟨(), u4, h4,
        (bind_ok_iff ..).mpr ⟨(), u5, h5, h6⟩⟩⟩⟩⟩
    · rename_i hF
      obtain ⟨_, u1, h1, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨y, u2, h2, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, u3, h3, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨z, u4, h4, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨_, sRec, h5, hk⟩ := (bind_ok_iff ..).mp h
      refine ⟨sRec, ?_, hk⟩
      rw [ite_eq_right hF]
      exact (bind_ok_iff ..).mpr ⟨(), u1, h1, (bind_ok_iff ..).mpr ⟨y, u2, h2,
        (bind_ok_iff ..).mpr ⟨(), u3, h3, (bind_ok_iff ..).mpr ⟨z, u4, h4, h5⟩⟩⟩⟩
  obtain ⟨sRec, hRecBranch, hBody⟩ := hPeelRec hBody
  have hExistRec' : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 →
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = MAGIC_INS_RECPT ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pool = pool.key ∧
      (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).owner = (ms[2]'(by omega)).key := by
    intro hNe
    have hK2 : (ms[2]'(by omega)).key = owner.key := by simp [hMsEq]
    rw [hK2]
    exact hExistRec hNe
  obtain ⟨hMRec, hSpRec, hRecMag, hRecPool, hRecSh⟩ :=
    op1_rec_branch_post S h10 hK0 hK1 hRecSz hExistRec' hRMEq.symm hRecBranch
  -- Peel `oldRecSh`, `oldMin`, `checkedAdd64`, `getClockSlot`, 6 writes, `stackAlloc 56` + 7 stores, CPI, `log64`
  obtain ⟨oldRecSh, hL1, hBody⟩ := ro_peel (ro_loadU64 _ _) hBody
  obtain ⟨hOldShEq, _⟩ := SvmStep.ok.inj hL1
  obtain ⟨_, _, hBody⟩ := ro_peel (ro_loadU64 _ _) hBody
  obtain ⟨newRecSh, hAdd, hBody⟩ := ro_peel (ro_checkedAdd64 _ _) hBody
  have hAddNoWrap : oldRecSh.toNat ≤ newRecSh.toNat := by
    unfold checkedAdd64 at hAdd
    obtain ⟨_, hReq, hP⟩ := ro_peel (ro_require _ _) hAdd
    obtain ⟨hGe, _⟩ := (require_ok_iff ..).mp hReq
    obtain ⟨hEq, _⟩ := SvmStep.ok.inj hP
    rw [← hEq]
    exact UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
  obtain ⟨curSlot, sClk, hClk, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨hMClk, hSpClk⟩ := moi_getClockSlot hSpRec hClk
  obtain ⟨_, sW0, hW0, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sW1, hW1, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sW2, hW2, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sW3, hW3, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sW4, hW4, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sW5, hW5, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨accs7, sA0, hA0, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hA0
  have hAl56 : ((56 : UInt64) + 7 &&& 18446744073709551608) = 56 := by decide
  rw [hAl56] at hBody
  obtain ⟨_, sA1, hA1, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA2, hA2, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA3, hA3, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA4, hA4, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA5, hA5, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA6, hA6, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨_, sA7, hA7, hBody⟩ := (bind_ok_iff ..).mp hBody
  obtain ⟨uC, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp hBody
  cases uC
  unfold log64 sysLog64 at hLog
  obtain ⟨_, hPostEq⟩ := SvmStep.ok.inj hLog
  have hPostMem : sPost.mem = sCpi.mem := by
    rw [← hPostEq]
  change storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares nt sClk = .ok () sW0 at hW0
  change storeU64 (S.slots.dataPtr 1) InsRecOff.shares newRecSh sW0 = .ok () sW1 at hW1
  change storeU32 (S.slots.dataPtr 1) InsRecOff.lastDepositBucket _ sW1 = .ok () sW2 at hW2
  change storeU64 (S.slots.dataPtr 1) InsRecOff.lastDepositSlot curSlot sW2 = .ok () sW3 at hW3
  change storeU64 (S.slots.dataPtr 1) InsRecOff.startSlot curSlot sW3 = .ok () sW4 at hW4
  change storeU64 (S.slots.dataPtr 1) InsRecOff.minShares _ sW4 = .ok () sW5 at hW5
  have hSz136 : InsRecOff.size.toNat = 136 := rfl
  have hSz168 : InsPoolOff.size.toNat = 168 := rfl
  have hW0M : MemOnlyIn (StkOr01 S (by omega)) sClk sW0 := by
    have hOff : InsPoolOff.totalShares.toNat = 16 := rfl
    have hA : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span hW0 (by omega) fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
  have hRecU64 (off : UInt64) (ho : off.toNat + 8 ≤ 136) {u v : SvmState} {w : UInt64}
      (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
      MemOnlyIn (StkOr01 S (by omega)) u v := by
    have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hW2M : MemOnlyIn (StkOr01 S (by omega)) sW1 sW2 := by
    have hOff : InsRecOff.lastDepositBucket.toNat = 4 := rfl
    have hA : (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket).toNat =
        (S.slots.dataPtr 1).toNat + 4 := u64_add_toNat_noWrap (by omega)
    exact moi_storeU32_span hW2 (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hHiNat : STACK_MEM_HI.toNat = 0x300000000 := rfl
  have hSub96 : (STACK_MEM_HI - 96).toNat = 0x300000000 - 96 := stackSub_toNat 96 (by decide)
  have hSt64 : ∀ {p o w : UInt64} {u v : SvmState}, storeU64 p o w u = .ok () v → v.stackSp = u.stackSp := by
    intro _ _ _ _ _ h
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
    rfl
  have hSt32 : ∀ {p o : UInt64} {w : UInt32} {u v : SvmState},
      storeU32 p o w u = .ok () v → v.stackSp = u.stackSp := by
    intro _ _ _ _ _ h
    obtain ⟨_, rfl⟩ := SvmStep.ok.inj h
    rfl
  have hSpW5 : sW5.stackSp = STACK_MEM_HI - 40 :=
    (hSt64 hW5).trans ((hSt64 hW4).trans ((hSt64 hW3).trans
      ((hSt32 hW2).trans ((hSt64 hW1).trans ((hSt64 hW0).trans hSpClk)))))
  have hSp96 : sW5.stackSp - 56 = STACK_MEM_HI - 96 := by
    rw [hSpW5]
    decide
  have hSpA7 : sA7.stackSp = STACK_MEM_HI - 96 :=
    (hSt64 hA7).trans ((hSt64 hA6).trans ((hSt64 hA5).trans ((hSt64 hA4).trans
      ((hSt64 hA3).trans ((hSt64 hA2).trans ((hSt64 hA1).trans hSp96))))))
  have hMAccs : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sW5 sA7 := by
    have hAccsU64 (o : UInt64) (ho : o.toNat + 8 ≤ 56) {u v : SvmState} {w : UInt64}
        (h : storeU64 (sW5.stackSp - 56) o w u = .ok () v) :
        MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) u v := by
      rw [hSp96] at h
      have hA : (STACK_MEM_HI - 96 + o).toNat = (STACK_MEM_HI - 96).toNat + o.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact moi_storeU64_span h (by omega) fun x _ hx2 => by omega
    have hMAl56 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat) sW5
        { sW5 with stackSp := sW5.stackSp - 56 } := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
    exact moi_trans hMAl56 (moi_trans (hAccsU64 0 (by decide) hA1)
      (moi_trans (hAccsU64 8 (by decide) hA2) (moi_trans (hAccsU64 16 (by decide) hA3)
        (moi_trans (hAccsU64 24 (by decide) hA4) (moi_trans (hAccsU64 32 (by decide) hA5)
          (moi_trans (hAccsU64 40 (by decide) hA6) (hAccsU64 48 (by decide) hA7)))))))
  have hMPre : MemOnlyIn (StkOr01 S (by omega)) s0 sA7 :=
    moi_trans (moi_mono hMRec fun _ hx => Or.inr (Or.inr hx))
      (moi_trans (moi_mono hMClk fun _ hx => Or.inl hx)
      (moi_trans hW0M (moi_trans (hRecU64 InsRecOff.shares (by decide) hW1)
        (moi_trans hW2M (moi_trans (hRecU64 InsRecOff.lastDepositSlot (by decide) hW3)
          (moi_trans (hRecU64 InsRecOff.startSlot (by decide) hW4)
            (moi_trans (hRecU64 InsRecOff.minShares (by decide) hW5)
              (moi_mono hMAccs fun _ hx => Or.inl hx))))))))
  have hStkAcc : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := stackHi_le_accLo
  have hCoreA7 : memReadPubkey sA7.mem (AccountView.keyPtr (S.slots.slotPtr 9)) =
      (ms[9]'(by omega)).key := by
    rw [hK9, ← hCoreKey0]
    have hLo9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).1
    have hInf9 := (S.slots.slot_info (S.nonDup ⟨9, by omega⟩)).2.1
    dsimp only at hLo9 hInf9
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKNW9 : (AccountView.keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
      u64_add_toNat_noWrap (by omega)
    have hNe90 : (⟨9, by omega⟩ : Fin ms.length) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (show (9 : Nat) ≠ 0 by decide)
    have hNe91 : (⟨9, by omega⟩ : Fin ms.length) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (show (9 : Nat) ≠ 1 by decide)
    exact memReadPubkey_eq_of_mem_bytes (s1 := sA7) (s2 := s0)
      (p := AccountView.keyPtr (S.slots.slotPtr 9)) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := AccountView.keyPtr (S.slots.slotPtr 9))
          (b := UInt64.ofNat k) (by omega)
        refine hMPre.memOut _ ?_
        rintro (hStk | ⟨h01, h02⟩ | ⟨h11, h12⟩)
        · omega
        · rcases TxCommitFrame.slotDisjoint hNe90 (S.nonDup ⟨9, by omega⟩)
            (S.nonDup ⟨0, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
        · rcases TxCommitFrame.slotDisjoint hNe91 (S.nonDup ⟨9, by omega⟩)
            (S.nonDup ⟨1, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
  -- `dep_cpi_preserves_slot` for slots 0 & 1
  have hHdrsA7 : ∀ j : Fin ms.length, j.val ≥ 2 → j.val < 9 →
      sA7.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := fun j hj2 _ =>
    (slotFrameInv_of_stkOr01 (cpi := cpi) (calleeKey := core.key) (by omega)
      (i := j) hj2 (slotFrameInv_init S core.key j) hMPre).dataLens j
  obtain ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩ :=
    accs7_stage_reads (by simpa only [hSp96] using hA1) (by simpa only [hSp96] using hA2)
      (by simpa only [hSp96] using hA3) (by simpa only [hSp96] using hA4)
      (by simpa only [hSp96] using hA5) (by simpa only [hSp96] using hA6)
      (by simpa only [hSp96] using hA7)
  rw [← hSp96] at hT0 hT1 hT2 hT3 hT4 hT5 hT6
  have hCpiPres (j : Fin ms.length) (hj2 : j.val < 2) {p len : UInt64}
      (hW : FrameAuto.WithinSlot S.slots j p len) : AccMemUnchanged sA7 sCpi p len :=
    dep_cpi_preserves_slot S h10 hSpA7 hT0 hT1 hT2 hT3 hT4 hT5 hT6 hHdrsA7 hCpi hj2 hW
  have hSlotCommit {j : Fin ms.length} (hj2 : j.val < 2)
      (hWrM : metaIsWritable ms (ms[j.val]'j.isLt).key = true)
      {key : Pubkey} (hKj : (ms[j.val]'j.isLt).key = key) {a' : ChainAcct}
      (hA' : (runInsCpi c pid ms sg ix cpi).accts key = some a') :
      a'.owner = (c.acctOrEmpty key).owner ∧ a'.data.size = (c.acctOrEmpty key).data.size ∧
      (∀ k, k < (c.acctOrEmpty key).data.size →
        byteArrayRead a'.data k = sA7.mem (S.slots.dataPtr j.val + UInt64.ofNat k)) := by
    rw [hRunEq, commitTx_eq_of_mem_eq c ms sg (s1 := sPost) (s2 := sCpi) hPostMem] at hA'
    have hInfJ := (S.slots.slot_info (S.nonDup j)).2.1
    have hSzLt : (S.slots.acct j).data.size < 2 ^ 64 := by omega
    have hSzNat : (UInt64.ofNat (S.slots.acct j).data.size).toNat = (S.slots.acct j).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt]
    have h88_u : (88 : UInt64).toNat = 88 := rfl
    have h88Sz : (88 + UInt64.ofNat (S.slots.acct j).data.size).toNat =
        88 + (S.slots.acct j).data.size := by
      rw [u64_add_toNat_noWrap (a := 88) (b := UInt64.ofNat (S.slots.acct j).data.size) (by omega),
        h88_u, hSzNat]
    have hPresMem : ∀ x, inSpan (S.slots.slotPtr j.val)
        (88 + UInt64.ofNat (S.slots.acct j).data.size) x → sCpi.mem x = sA7.mem x := by
      intro x hx
      have hW : FrameAuto.WithinSlot S.slots j (S.slots.slotPtr j.val)
          (88 + UInt64.ofNat (S.slots.acct j).data.size) := by
        unfold FrameAuto.WithinSlot FrameAuto.slotSize
        refine ⟨Nat.le_refl _, ?_⟩
        rw [h88Sz]
        omega
      exact (hCpiPres j hj2 hW x hx).symm
    have hCpiHdr : ∀ x, (S.slots.slotPtr j.val).toNat ≤ x.toNat →
        x.toNat < (S.slots.slotPtr j.val).toNat + 88 → sCpi.mem x = S.slots.sPre.mem x := by
      intro x hx1 hx2
      have hLoJ := (S.slots.slot_info (S.nonDup j)).1
      have h1 := hPresMem x (by
        unfold inSpan
        omega)
      refine h1.trans (hMPre.memOut x ?_)
      rintro (hStk | ⟨h01, _⟩ | ⟨h11, _⟩)
      · omega
      · by_cases hj0 : j = ⟨0, by omega⟩
        · rw [hj0] at hx1 hx2
          dsimp only at hx1 hx2
          omega
        · rcases TxCommitFrame.slotDisjoint hj0 (S.nonDup j) (S.nonDup ⟨0, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · by_cases hj1 : j = ⟨1, by omega⟩
        · rw [hj1] at hx1 hx2
          dsimp only at hx1 hx2
          omega
        · rcases TxCommitFrame.slotDisjoint hj1 (S.nonDup j) (S.nonDup ⟨1, by omega⟩) with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
    have hOwnEq : memReadPubkey sCpi.mem (S.slots.slotPtr j.val + ABI.accOwnerOffset) =
        (S.slots.acct j).owner := by
      rw [← (S.facts j.val j.isLt).owner]
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hNW : (S.slots.slotPtr j.val + ABI.accOwnerOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 40 := u64_add_toNat_noWrap (by omega)
      exact memReadPubkey_eq_of_mem_bytes (s1 := sCpi) (s2 := S.slots.sPre)
        (p := S.slots.slotPtr j.val + ABI.accOwnerOffset) fun k hk => by
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accOwnerOffset)
            (b := UInt64.ofNat k) (by omega)
          exact hCpiHdr _ (by omega) (by omega)
    have hLenEq : sCpi.readU64 (S.slots.slotPtr j.val + ABI.accDataLenOffset) =
        UInt64.ofNat (S.slots.acct j).data.size := by
      rw [← (S.facts j.val j.isLt).dataLen]
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hNW : (S.slots.slotPtr j.val + ABI.accDataLenOffset).toNat =
          (S.slots.slotPtr j.val).toNat + 80 := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_mem_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap (a := S.slots.slotPtr j.val + ABI.accDataLenOffset)
        (b := UInt64.ofNat k) (by omega)
      exact hCpiHdr _ (by omega) (by omega)
    have hAcctEq : S.slots.acct j = c.acctOrEmpty key := by
      unfold TxSlotBundle.acct TxSlotBundle.key TxSlotBundle.accMeta
      rw [hKj]
    have hCom := commitTx_writable_slot S sCpi j hWrM
    dsimp only at hCom
    rw [hKj, hA'] at hCom
    by_cases hLamZ : ((readChainAcctFromSlot sCpi key (S.slots.slotPtr j.val)
        (c.acctOrEmpty key).executable).lamports == 0) = true
    · rw [ite_eq_left hLamZ] at hCom
      cases hCom
    · rw [ite_eq_right hLamZ] at hCom
      have hEqA := Option.some.inj hCom
      refine ⟨?_, ?_, ?_⟩
      · rw [hEqA]
        unfold readChainAcctFromSlot
        dsimp only
        change memReadPubkey sCpi.mem (S.slots.slotPtr j.val + ABI.accOwnerOffset) =
          (c.acctOrEmpty key).owner
        rw [hOwnEq, hAcctEq]
      · rw [hEqA]
        unfold readChainAcctFromSlot
        dsimp only
        rw [readByteArray_size, hLenEq, hSzNat, hAcctEq]
      · intro k hk
        rw [hEqA]
        rw [← hAcctEq] at hk
        have hB := readChainAcctFromSlot_byte sCpi key (S.slots.slotPtr j.val)
          (c.acctOrEmpty key).executable k (by
            rw [hLenEq, hSzNat]
            exact hk)
        rw [hB]
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hDatNW : (S.slots.dataPtr j.val).toNat = (S.slots.slotPtr j.val).toNat + 88 :=
          u64_add_toNat_noWrap (by omega)
        have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr j.val)
          (b := UInt64.ofNat k) (by omega)
        change sCpi.mem (S.slots.dataPtr j.val + UInt64.ofNat k) =
          sA7.mem (S.slots.dataPtr j.val + UInt64.ofNat k)
        exact hPresMem _ (by
          unfold inSpan
          rw [h88Sz]
          omega)
  obtain ⟨hP'Own, hP'Sz, hP'Bytes⟩ := hSlotCommit (j := ⟨0, by omega⟩) (show (0 : Nat) < 2 by decide) hWr0 hK0 hP'Eq
  obtain ⟨hR'Own, hR'Sz, hR'Bytes⟩ := hSlotCommit (j := ⟨1, by omega⟩) (show (1 : Nat) < 2 by decide) hWr1 hK1 hR'Eq
  have hNe01 : (⟨0, by omega⟩ : Fin ms.length) ≠ ⟨1, by omega⟩ :=
    Fin.ne_of_val_ne (show (0 : Nat) ≠ 1 by decide)
  have hDisj01 := TxCommitFrame.slotDisjoint hNe01 (S.nonDup ⟨0, by omega⟩) (S.nonDup ⟨1, by omega⟩)
  -- Post-`sRec` writes touch only stack, pool `[16..24)`, receipt `[4..16)` and `[80..136)`
  have hMPostRec : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
      ((S.slots.dataPtr 0).toNat + 16 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 24) ∨
      ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 16) ∨
      ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136))
      sRec sA7 := by
    have hP0Tot : (S.slots.dataPtr 0 + InsPoolOff.totalShares).toNat = (S.slots.dataPtr 0).toNat + 16 :=
      u64_add_toNat_noWrap (by
        have : InsPoolOff.totalShares.toNat = 16 := rfl
        omega)
    have hR8 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        ((S.slots.dataPtr 0).toNat + 16 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 24) ∨
        ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 16) ∨
        ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)) sW0 sW1 := by
      have hA : (S.slots.dataPtr 1 + InsRecOff.shares).toNat = (S.slots.dataPtr 1).toNat + 8 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.shares.toNat = 8 := rfl
          omega)
      exact moi_storeU64_span hW1 (by omega) fun x hx1 hx2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hR4 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
        ((S.slots.dataPtr 0).toNat + 16 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 24) ∨
        ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 16) ∨
        ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)) sW1 sW2 := by
      have hA : (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket).toNat = (S.slots.dataPtr 1).toNat + 4 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.lastDepositBucket.toNat = 4 := rfl
          omega)
      exact moi_storeU32_span hW2 (by omega) fun x hx1 hx2 => Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    have hR80 (off : UInt64) (h1 : 80 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 136)
        {u v : SvmState} {w : UInt64} (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
        MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
          ((S.slots.dataPtr 0).toNat + 16 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 0).toNat + 24) ∨
          ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 16) ∨
          ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)) u v := by
      have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
        u64_add_toNat_noWrap (by omega)
      exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
    change storeU64 (S.slots.dataPtr 0) InsPoolOff.totalShares nt sClk = .ok () sW0 at hW0
    exact moi_trans (moi_mono hMClk fun _ hx => Or.inl hx)
      (moi_trans (moi_storeU64_span hW0 (by omega) fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩))
        (moi_trans hR8 (moi_trans hR4
          (moi_trans (hR80 InsRecOff.lastDepositSlot (by decide) (by decide) hW3)
            (moi_trans (hR80 InsRecOff.startSlot (by decide) (by decide) hW4)
              (moi_trans (hR80 InsRecOff.minShares (by decide) (by decide) hW5)
                (moi_mono hMAccs fun _ hx => Or.inl hx)))))))
  have hP'Mag : (InsPoolView.readBytes p'.data).magic = MAGIC_INS_POOL := by
    rw [← hPoolMag]
    have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
    dsimp only at hLo0
    have hA0' : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key := congrArg c.acctOrEmpty hK0
    have hPre32 : s0.readU32 (S.slots.dataPtr 0) = (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).magic := by
      have hR := (S.facts 0 (by omega)).readU32 0 (by
        change (0 : UInt64).toNat + 4 ≤ (S.slots.acct ⟨0, by omega⟩).data.size
        have : (0 : UInt64).toNat = 0 := rfl
        rw [hA0']
        omega)
      rw [hA0', UInt64.add_zero] at hR
      have hEq0 : s0.readU32 (S.slots.dataPtr 0) = S.slots.sPre.readU32 (S.slots.dataPtr 0) := by
        show memReadU32 s0.mem _ = memReadU32 S.slots.sPre.mem _
        rw [hS0Mem]
      rw [hEq0]
      exact hR
    have hPost32 : (InsPoolView.readBytes p'.data).magic = sA7.readU32 (S.slots.dataPtr 0) := by
      change byteArrayReadU32 p'.data 0 = sA7.readU32 (S.slots.dataPtr 0)
      unfold byteArrayReadU32 SvmState.readU32
      have h0 := hP'Bytes 0 (by omega)
      have h1 := hP'Bytes 1 (by omega)
      have h2 := hP'Bytes 2 (by omega)
      have h3 := hP'Bytes 3 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
      rw [h0, h1, h2, h3]
      rfl
    have hEq32 : sA7.readU32 (S.slots.dataPtr 0) = s0.readU32 (S.slots.dataPtr 0) := by
      refine readU32_eq_of_mem_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 0) (b := UInt64.ofNat k) (by omega)
      refine (hMPostRec.memOut _ ?_).trans (hMRec.memOut _ ?_)
      · rintro (hStk | ⟨h01, _⟩ | ⟨h11, h12⟩ | ⟨h11, h12⟩)
        · omega
        · omega
        · rcases hDisj01 with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
        · rcases hDisj01 with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      · rintro ⟨h11, h12⟩
        rcases hDisj01 with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
    exact (hPost32.trans hEq32).trans hPre32
  have hP'Core : (InsPoolView.readBytes p'.data).core = core.key := by
    rw [← hPoolCore]
    have hLo0 := (S.slots.slot_info (S.nonDup ⟨0, by omega⟩)).1
    dsimp only at hLo0
    have hA0' : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key := congrArg c.acctOrEmpty hK0
    have hByteEq : ∀ k, k < 32 → byteArrayRead p'.data (24 + k) =
        byteArrayRead (c.acctOrEmpty pool.key).data (24 + k) := by
      intro k hk
      have hB := hP'Bytes (24 + k) (by omega)
      have hKNat : (UInt64.ofNat (24 + k)).toNat = 24 + k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 0) (b := UInt64.ofNat (24 + k)) (by omega)
      have hPres : sA7.mem (S.slots.dataPtr 0 + UInt64.ofNat (24 + k)) =
          s0.mem (S.slots.dataPtr 0 + UInt64.ofNat (24 + k)) := by
        refine (hMPostRec.memOut _ ?_).trans (hMRec.memOut _ ?_)
        · rintro (hStk | ⟨_, h02⟩ | ⟨h11, h12⟩ | ⟨h11, h12⟩)
          · omega
          · omega
          · rcases hDisj01 with hL | hR
            · dsimp only at hL
              omega
            · dsimp only at hR
              omega
          · rcases hDisj01 with hL | hR
            · dsimp only at hL
              omega
            · dsimp only at hR
              omega
        · rintro ⟨h11, h12⟩
          rcases hDisj01 with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
      have hPre : s0.mem (S.slots.dataPtr 0 + UInt64.ofNat (24 + k)) =
          byteArrayRead (c.acctOrEmpty pool.key).data (24 + k) := by
        have hR := (S.facts 0 (by omega)).readU8 (UInt64.ofNat (24 + k)) (by
          rw [hA0', hKNat]
          omega)
        rw [hA0', hKNat] at hR
        exact hR
      exact hB.trans (hPres.trans hPre)
    change byteArrayReadPubkey p'.data 24 = byteArrayReadPubkey (c.acctOrEmpty pool.key).data 24
    have hW (o : Nat) (ho : o + 8 ≤ 32) :
        byteArrayReadU64 p'.data (24 + o) = byteArrayReadU64 (c.acctOrEmpty pool.key).data (24 + o) := by
      unfold byteArrayReadU64 byteArrayReadU32
      simp only [Nat.add_assoc]
      rw [hByteEq o (by omega), hByteEq (o + 1) (by omega), hByteEq (o + 2) (by omega),
        hByteEq (o + 3) (by omega), hByteEq (o + 4) (by omega), hByteEq (o + (4 + 1)) (by omega),
        hByteEq (o + (4 + 2)) (by omega), hByteEq (o + (4 + 3)) (by omega)]
    unfold byteArrayReadPubkey
    rw [show (24 : Nat) = 24 + 0 from rfl, hW 0 (by decide), hW 8 (by decide),
      hW 16 (by decide), hW 24 (by decide)]
  have hR'Mag : (InsReceiptView.readBytes r'.data).magic = MAGIC_INS_RECPT := by
    rw [← hRecMag]
    have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
    dsimp only at hLo1
    have hEq32 : (InsReceiptView.readBytes r'.data).magic = sA7.readU32 (S.slots.dataPtr 1) := by
      change byteArrayReadU32 r'.data 0 = sA7.readU32 (S.slots.dataPtr 1)
      unfold byteArrayReadU32 SvmState.readU32
      have h0 := hR'Bytes 0 (by omega)
      have h1 := hR'Bytes 1 (by omega)
      have h2 := hR'Bytes 2 (by omega)
      have h3 := hR'Bytes 3 (by omega)
      simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
      rw [h0, h1, h2, h3]
      rfl
    have hEqA7 : sA7.readU32 (S.slots.dataPtr 1) = sRec.readU32 (S.slots.dataPtr 1) := by
      refine readU32_eq_of_mem_eq fun k hk => ?_
      have hKNat : (UInt64.ofNat k).toNat = k := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1) (b := UInt64.ofNat k) (by omega)
      refine hMPostRec.memOut _ ?_
      rintro (hStk | ⟨h01, h02⟩ | ⟨h11, _⟩ | ⟨h11, _⟩)
      · omega
      · rcases hDisj01 with hL | hR
        · dsimp only at hL
          omega
        · dsimp only at hR
          omega
      · omega
      · omega
    simpa only [InsRecOff.magic, UInt64.add_zero] using hEq32.trans hEqA7
  have hR'Pool : (InsReceiptView.readBytes r'.data).pool = pool.key := by
    rw [← hRecPool]
    have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
    dsimp only at hLo1
    have hA16 : (S.slots.dataPtr 1 + InsRecOff.pool).toNat = (S.slots.dataPtr 1).toNat + 16 :=
      u64_add_toNat_noWrap (by
        have : InsRecOff.pool.toNat = 16 := rfl
        omega)
    have hU64At (off : Nat) (ho : off + 8 ≤ 136) :
        byteArrayReadU64 r'.data off = sA7.readU64 (S.slots.dataPtr 1 + UInt64.ofNat off) := by
      unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
      dsimp only
      have hb (k : Nat) (hk : k < 8) :
          byteArrayRead r'.data (off + k) =
            sA7.mem (S.slots.dataPtr 1 + UInt64.ofNat off + UInt64.ofNat k) := by
        rw [hR'Bytes (off + k) (by omega), UInt64.add_assoc, UInt64.ofNat_add]
      have h0 : byteArrayRead r'.data off = sA7.mem (S.slots.dataPtr 1 + UInt64.ofNat off) := by
        simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hb 0 (by decide)
      simp only [Nat.add_assoc]
      rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rfl
    have hEqPk : (InsReceiptView.readBytes r'.data).pool =
        memReadPubkey sA7.mem (S.slots.dataPtr 1 + InsRecOff.pool) := by
      change byteArrayReadPubkey r'.data 16 = memReadPubkey sA7.mem (S.slots.dataPtr 1 + InsRecOff.pool)
      unfold byteArrayReadPubkey memReadPubkey
      rw [hU64At 16 (by decide), hU64At 24 (by decide), hU64At 32 (by decide), hU64At 40 (by decide)]
      simp only [memReadU64_eq_readU64 (s := sA7), show InsRecOff.pool = UInt64.ofNat 16 from rfl,
        UInt64.add_assoc]
      rfl
    have hEqA7 := memReadPubkey_eq_of_mem_bytes (s1 := sA7) (s2 := sRec)
      (p := S.slots.dataPtr 1 + InsRecOff.pool) fun k hk => by
        have hKNat : (UInt64.ofNat k).toNat = k := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1 + InsRecOff.pool)
          (b := UInt64.ofNat k) (by omega)
        refine hMPostRec.memOut _ ?_
        rintro (hStk | ⟨h01, h02⟩ | ⟨_, h12⟩ | ⟨h11, _⟩)
        · omega
        · rcases hDisj01 with hL | hR
          · dsimp only at hL
            omega
          · dsimp only at hR
            omega
        · omega
        · omega
    exact hEqPk.trans hEqA7
  have hR'NoWrap : (if (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
        then 0 else (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares).toNat ≤
      (InsReceiptView.readBytes r'.data).shares.toNat := by
    have hShA7 : sA7.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = newRecSh := by
      have hW1Eq : sW1.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = newRecSh := by
        obtain ⟨_, rfl⟩ := SvmStep.ok.inj hW1
        exact readU64_writeU64_same' sW0 (S.slots.dataPtr 1 + InsRecOff.shares) newRecSh
      have hA8 : (S.slots.dataPtr 1 + InsRecOff.shares).toNat = (S.slots.dataPtr 1).toNat + 8 :=
        u64_add_toNat_noWrap (by
          have : InsRecOff.shares.toNat = 8 := rfl
          omega)
      have hM17 : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
          ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 8) ∨
          ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136))
          sW1 sA7 := by
        have hR80 (off : UInt64) (h1 : 80 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 136)
            {u v : SvmState} {w : UInt64} (h : storeU64 (S.slots.dataPtr 1) off w u = .ok () v) :
            MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
              ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 8) ∨
              ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)) u v := by
          have hA : (S.slots.dataPtr 1 + off).toNat = (S.slots.dataPtr 1).toNat + off.toNat :=
            u64_add_toNat_noWrap (by omega)
          exact moi_storeU64_span h (by omega) fun x hx1 hx2 => Or.inr (Or.inr ⟨by omega, by omega⟩)
        have hW2' : MemOnlyIn (fun x => x.toNat < STACK_MEM_HI.toNat ∨
            ((S.slots.dataPtr 1).toNat + 4 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 8) ∨
            ((S.slots.dataPtr 1).toNat + 80 ≤ x.toNat ∧ x.toNat < (S.slots.dataPtr 1).toNat + 136)) sW1 sW2 := by
          have hA : (S.slots.dataPtr 1 + InsRecOff.lastDepositBucket).toNat = (S.slots.dataPtr 1).toNat + 4 :=
            u64_add_toNat_noWrap (by
              have : InsRecOff.lastDepositBucket.toNat = 4 := rfl
              omega)
          exact moi_storeU32_span hW2 (by omega) fun x hx1 hx2 => Or.inr (Or.inl ⟨by omega, by omega⟩)
        exact moi_trans hW2'
          (moi_trans (hR80 InsRecOff.lastDepositSlot (by decide) (by decide) hW3)
            (moi_trans (hR80 InsRecOff.startSlot (by decide) (by decide) hW4)
              (moi_trans (hR80 InsRecOff.minShares (by decide) (by decide) hW5)
                (moi_mono hMAccs fun _ hx => Or.inl hx))))
      have hEq := readU64_eq_of_mem_eq (s1 := sA7) (s2 := sW1)
        (p := S.slots.dataPtr 1 + InsRecOff.shares) fun k hk => by
          have hLo1 := (S.slots.slot_info (S.nonDup ⟨1, by omega⟩)).1
          dsimp only at hLo1
          have hKNat : (UInt64.ofNat k).toNat = k := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hAdd := u64_add_toNat_noWrap (a := S.slots.dataPtr 1 + InsRecOff.shares)
            (b := UInt64.ofNat k) (by omega)
          exact hM17.memOut _ (by omega)
      exact hEq.trans hW1Eq
    have hR'ShEq : (InsReceiptView.readBytes r'.data).shares = newRecSh := by
      change byteArrayReadU64 r'.data 8 = newRecSh
      rw [← hShA7]
      unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
      dsimp only
      have hb (k : Nat) (hk : k < 8) :
          byteArrayRead r'.data (8 + k) =
            sA7.mem (S.slots.dataPtr 1 + InsRecOff.shares + UInt64.ofNat k) := by
        rw [hR'Bytes (8 + k) (by omega), UInt64.add_assoc,
          show InsRecOff.shares = UInt64.ofNat 8 from rfl, UInt64.ofNat_add]
      have h0 : byteArrayRead r'.data 8 = sA7.mem (S.slots.dataPtr 1 + InsRecOff.shares) := by
        simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] using hb 0 (by decide)
      simp only [Nat.add_assoc]
      rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
        hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
      simp only [UInt64.add_assoc, UInt64.reduceAdd]
      rfl
    have hOldEq' : sRec.readU64 (S.slots.dataPtr 1 + InsRecOff.shares) = oldRecSh := hOldShEq
    rw [hR'ShEq, ← hRecSh, hOldEq']
    exact hAddNoWrap
  -- Package `op1_slot_frame`!
  refine ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, p', r',
    hMsEq, hP'Eq, hR'Eq, hP'Own.trans hPoolOwn, hP'Sz, hP'Mag, hP'Core, hR'Own.trans hRecOwn,
    hR'Sz.trans hRecSz, hR'Mag, hR'Pool, hR'NoWrap, ?_⟩
  intro hPidNeCore k hk0 hk1
  have hAccs7R := accs7_reads (p := sW5.stackSp - 56) (by
    rw [hSp96]
    omega) hA1 hA2 hA3 hA4 hA5 hA6 hA7
  have hNdDep : ([⟨3, by omega⟩, ⟨4, by omega⟩, ⟨2, by omega⟩, ⟨5, by omega⟩,
      ⟨6, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩] : List (Fin ms.length)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, Fin.mk.injEq]
    decide
  have hOpDep : (if (kind == 0) = true then IxOp.depositInsurance else IxOp.depositBuffer) =
      IxOp.depositInsurance ∨
      (if (kind == 0) = true then IxOp.depositInsurance else IxOp.depositBuffer) =
      IxOp.withdrawInsurance ∨
      (if (kind == 0) = true then IxOp.depositInsurance else IxOp.depositBuffer) =
      IxOp.depositBuffer ∨
      (if (kind == 0) = true then IxOp.depositInsurance else IxOp.depositBuffer) =
      IxOp.withdrawBuffer := by
    by_cases hk : (kind == 0) = true
    · rw [ite_eq_left hk]
      exact Or.inl rfl
    · rw [ite_eq_right hk]
      exact Or.inr (Or.inr (Or.inl rfl))
  have hPostAll : ∀ i : Fin ms.length, 2 ≤ i.val →
      SlotPostInv (cpi := cpi) S (ms[9]'(by omega)).key i sPost := by
    intro i hi2
    have hInvA7 := slotFrameInv_of_stkOr01 (cpi := cpi) (calleeKey := (ms[9]'(by omega)).key)
      (by omega) hi2 (slotFrameInv_init S _ i) hMPre
    have hPostCpi := cpiDeposit_slot_post S h10 hNdDep hAccs7R hOpDep hSpA7 hCoreA7 hCpi hInvA7
    exact slotPostInv_of_memEq hPostCpi hPostMem
  obtain ⟨hLiveFr, hNF⟩ := lift_non01_frame S (by omega) hPostAll
    (by
      rw [hK0]
      exact hk0)
    (by
      rw [hK1]
      exact hk1)
  rw [hRunEq]
  refine ⟨fun a hLk hOwn hLam => hLiveFr a hLk hOwn hLam (by
      rw [hK9]
      exact hPidNeCore),
    fun hCpiNF hPre => hNF hCpiNF hPidNz hPre⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
