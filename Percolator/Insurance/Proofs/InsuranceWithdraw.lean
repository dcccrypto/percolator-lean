import Percolator.Insurance.Audit.InsuranceCpi
import Percolator.Insurance.Proofs.InsuranceDepositCommit
import Percolator.Insurance.Proofs.InsuranceWithdrawCommit
import Percolator.Verify.InsuranceContract
import Percolator.Verify.PromiseDelayedExitFwdKit
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Insurance.Proofs.InsuranceWithdraw

Kernel-pure universal proofs for Half 2 Op 2 (`Withdraw`) directly over REAL compiled
`Percolator.InsuranceModule.dispatch` via `Query.CpiUpdate2` (`withdraw_eval_ok_iff`):
- `withdraw_cash_only_and_bounds : WithdrawCashOnlyAndBounds`
- `withdraw_rejects_invalid_call : WithdrawRejectsInvalidCall`
-/
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.Verify.HandlerCpiWriteback (byteArrayReadU64_patch_disjoint)
open LeanSVM.Verify.HandlerContract.Contract (byteArrayReadU64_patch_u64)
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Verify.PromiseInsBufDelayedExitFwd
open LeanSVM.Verify.ExitViewAuto

/-! ### Shared Dispatch, Prefix & Bridge Helpers -/

private theorem wd_insCpiOk_false_of_not_ok {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (hNo : ∀ s', InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) ≠ .ok () s') :
    insCpiOk c pid ms sg ix cpi = false ∧ (runInsCpi c pid ms sg ix cpi).accts = c.accts := by
  unfold insCpiOk runInsCpi executeChainTxnWithCpi Contract.succeeded
  cases h : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | ok u s' =>
    cases u
    exact absurd h (hNo s')
  | err e s' => simp [h]

private theorem wd_ixLt64 {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (S : LocalTxSetup c ms sg ix pid) : ix.size < 2 ^ 64 := by
  have := S.bounds.2.2
  omega

private theorem wd_dispatch_op2_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2) :
    let s0 := serializeTxWithCpi c ms sg ix pid cpi
    InsuranceModule.dispatch ACC_MEM_LO s0 = handleWithdraw ACC_MEM_LO s0 := by
  intro s0
  have hv := S.bounds.valid_input_withCpi pid cpi
  have hGe1 : UInt64.ofNat ix.size ≥ 1 := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (wd_ixLt64 S)]
    exact hIx
  have hB0 : s0.readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 := by
    have h1 : (serializeTxWithCpi c ms sg ix pid cpi).readU8
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) =
        byteArrayRead ix (0 : UInt64).toNat := S.ixByte 0 hIx
    simpa only [UInt64.toNat_zero, hOp] using h1
  unfold InsuranceModule.dispatch
  rw [bind_ok hv.parseIxOnly_valid]
  dsimp only
  simp only [SolanaM.require, decide_eq_true hGe1, ↓reduceIte, Bind.bind, SolanaM.bind,
    SolanaM.pure, loadU8, rawLoadU8]
  rw [show (serializeTxWithCpi c ms sg ix pid cpi).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 0) = 2 from hB0]
  rfl

private theorem wd_list_ge10 {α : Type} : ∀ {l : List α}, 10 ≤ l.length →
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 rest,
      l = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: rest, _ =>
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rest, rfl⟩
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_, _], h => by simp at h
  | [_, _, _], h => by simp at h
  | [_, _, _, _], h => by simp at h
  | [_, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _], h => by simp at h
  | [_, _, _, _, _, _, _, _, _], h => by simp at h

private theorem wd_floorMulDiv_eq (a b d : Nat) : floorMulDivNat a b d = floorMulDiv a b d := by
  unfold floorMulDivNat floorMulDiv
  by_cases h : d = 0
  · simp [h]
  · simp [h]

private theorem wd_matching_eq (c : Chain) (pool mkt : Pubkey) :
    matching c pool mkt = insMktMatchesPool c pool mkt := rfl

private theorem wd_cash_eq (c : Chain) (pool mkt : Pubkey) :
    withdrawCash c pool mkt = insWithdrawCash c pool mkt := by
  unfold withdrawCash insWithdrawCash
  rw [wd_matching_eq]
  by_cases hm : insMktMatchesPool c pool mkt = true
  · simp only [hm, ↓reduceIte]
    by_cases h0 : (InsPoolView.readBytes (c.acctOrEmpty pool).data).kind == 0
    · have hk : (poolOf c pool).kind = 0 := beq_iff_eq.mp h0
      simp [h0, hk, poolCashOff, Market.readBytes, Market.insuranceOff, MktOff.insurance]
    · have hk : (poolOf c pool).kind ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      simp [h0, beq_eq_false_iff_ne.mpr hk, poolCashOff, Market.readBytes, Market.bufferOff, MktOff.buffer]
  · simp [hm]

private theorem wd_payout_eq (c : Chain) (pool receipt mkt : Pubkey) (ix : ByteArray) :
    withdrawPayout c pool receipt mkt ix =
      insWithdrawPayout c pool receipt mkt (byteArrayReadU64 ix 1) := by
  unfold withdrawPayout withdrawLivePayout withdrawCapLimit insWithdrawPayout
  simp only [wd_cash_eq, wd_floorMulDiv_eq]
  rfl

private theorem wd_staying_lp_ratio {burn cash totSh payout : Nat}
    (hBurnLe : burn ≤ totSh) (hPayLeLive : payout ≤ floorMulDivNat burn cash totSh) :
    cash * (totSh - burn) ≤ (cash - payout) * totSh := by
  by_cases hT0 : totSh = 0
  · subst hT0
    simp
  · have hMul : payout * totSh ≤ burn * cash := by
      have h1 : payout * totSh ≤ ((burn * cash) / totSh) * totSh :=
        Nat.mul_le_mul_right totSh (by simpa [floorMulDivNat, hT0] using hPayLeLive)
      exact Nat.le_trans h1 (Nat.div_mul_le_self (burn * cash) totSh)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_right_distrib, Nat.mul_comm burn cash] at *
    have hSub : burn * cash ≤ cash * totSh := by
      rw [Nat.mul_comm burn cash]
      exact Nat.mul_le_mul_left cash hBurnLe
    omega

private theorem wd_commit_unchanged_of_apply {a : Contract} {s : Scope} {c : Chain} {k : Pubkey}
    (hLive : InsLive c s.metas) (hApp : a.apply c.acctOrEmpty k = c.acctOrEmpty k) :
    a.commit s c k = c.accts k := by
  simp only [Contract.commit, hApp]
  split
  · next hWr =>
    cases hLk : c.accts k with
    | none => simp [Chain.acctOrEmpty, hLk]
    | some acc =>
      have hNz : acc.lamports ≠ 0 := hLive k hWr acc hLk
      simp [Chain.acctOrEmpty, hLk, beq_false_of_ne hNz]
  · rfl

private theorem wd_words_apply_other {k x : Pubkey} (ws : Contract.Words) (db : AccountDb) (hne : x ≠ k) :
    (Contract.words k ws).apply db x = db x := by
  induction ws generalizing db with
  | nil => rfl
  | cons w ws ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp [hne]

private theorem wd_patch_byte_disj {ba : ByteArray} {p : Nat} {v : UInt64} {off : Nat}
    (hOut : off < p ∨ p + 8 ≤ off) :
    byteArrayRead (patch ba p (u64ToLeBytes v)) off = byteArrayRead ba off := by
  have hLen : (u64ToLeBytes v).length = 8 := rfl
  have hSz : (patch ba p (u64ToLeBytes v)).size = ba.size := patch_size ba p (u64ToLeBytes v)
  by_cases hIn : off < ba.size
  · rw [patch_byte hIn]
    simp only [byteArrayRead, hIn, ↓reduceDIte]
    rcases hOut with hLt | hGe
    · have hNot : ¬ (p ≤ off) := by omega
      simp only [hNot, ↓reduceIte]
    · have hNone : (u64ToLeBytes v)[off - p]? = none :=
        List.getElem?_eq_none (by
          rw [hLen]
          omega)
      by_cases hP : p ≤ off
      · simp only [hP, ↓reduceIte, hNone, Option.getD_none]
      · simp only [hP, ↓reduceIte]
  · have hIn' : ¬ (off < (patch ba p (u64ToLeBytes v)).size) := hSz ▸ hIn
    simp only [byteArrayRead, hIn, hIn', ↓reduceDIte]

private theorem wd_patch_u32_disj {ba : ByteArray} {p : Nat} {v : UInt64} {off : Nat}
    (hOut : off + 4 ≤ p ∨ p + 8 ≤ off) :
    byteArrayReadU32 (patch ba p (u64ToLeBytes v)) off = byteArrayReadU32 ba off := by
  unfold byteArrayReadU32
  rw [wd_patch_byte_disj (by omega), wd_patch_byte_disj (by omega),
    wd_patch_byte_disj (by omega), wd_patch_byte_disj (by omega)]

private theorem wd_patch_u64_disj {ba : ByteArray} {p : Nat} {v : UInt64} {off : Nat}
    (hOut : off + 8 ≤ p ∨ p + 8 ≤ off) :
    byteArrayReadU64 (patch ba p (u64ToLeBytes v)) off = byteArrayReadU64 ba off := by
  unfold byteArrayReadU64
  rw [wd_patch_u32_disj (by omega), wd_patch_u32_disj (by omega)]

private theorem wd_patch_pk_disj {ba : ByteArray} {p : Nat} {v : UInt64} {off : Nat}
    (hOut : off + 32 ≤ p ∨ p + 8 ≤ off) :
    byteArrayReadPubkey (patch ba p (u64ToLeBytes v)) off = byteArrayReadPubkey ba off := by
  unfold byteArrayReadPubkey
  rw [wd_patch_u64_disj (by omega), wd_patch_u64_disj (by omega),
    wd_patch_u64_disj (by omega), wd_patch_u64_disj (by omega)]

private theorem wd_patch_poolView {bs : ByteArray} {newTot : UInt64}
    (hSz : InsPoolOff.size.toNat ≤ bs.size) :
    InsPoolView.readBytes (patch bs InsPoolOff.totalShares.toNat (u64ToLeBytes newTot)) =
      { InsPoolView.readBytes bs with totalShares := newTot } := by
  have hFit : 16 + 8 ≤ bs.size := by
    have : InsPoolOff.size.toNat = 168 := rfl
    omega
  simp only [InsPoolView.readBytes, InsPoolView.magicOff, InsPoolView.bumpOff, InsPoolView.kindOff,
    InsPoolView.cooldownOff, InsPoolView.totalSharesOff, InsPoolView.coreOff, InsPoolView.dexOff,
    InsPoolView.marketOff, InsPoolView.quoteMintOff, InsPoolView.delayOff, InsPoolView.marketIdOff,
    InsPoolOff.totalShares, UInt64.reduceToNat]
  rw [wd_patch_u32_disj (by decide), wd_patch_byte_disj (by decide),
    wd_patch_byte_disj (by decide), wd_patch_u64_disj (by decide),
    byteArrayReadU64_patch_u64 (ba := bs) (off := 16) (v := newTot) hFit,
    wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide),
    wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide),
    wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide)]

private theorem wd_patch_recView {bs : ByteArray} {nSh nMin nPend nReq nUnl nCap : UInt64}
    (hSz : bs.size = InsRecOff.size.toNat) :
    let b1 := patch bs InsRecOff.shares.toNat (u64ToLeBytes nSh)
    let b2 := patch b1 InsRecOff.minShares.toNat (u64ToLeBytes nMin)
    let b3 := patch b2 InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes nPend)
    let b4 := patch b3 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes nReq)
    let b5 := patch b4 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes nUnl)
    let b6 := patch b5 InsRecOff.exitCapPayout.toNat (u64ToLeBytes nCap)
    InsReceiptView.readBytes b6 =
      { InsReceiptView.readBytes bs with
        shares := nSh, minShares := nMin, pending := nPend,
        requestSlot := nReq, unlock := nUnl, exitCap := nCap } := by
  intro b1 b2 b3 b4 b5 b6
  have s0 : bs.size = 136 := hSz
  have s1 : b1.size = 136 := by simp [b1, patch_size, s0]
  have s2 : b2.size = 136 := by simp [b2, patch_size, s1]
  have s3 : b3.size = 136 := by simp [b3, patch_size, s2]
  have s4 : b4.size = 136 := by simp [b4, patch_size, s3]
  have s5 : b5.size = 136 := by simp [b5, patch_size, s4]
  have h1 : byteArrayReadU64 b1 8 = nSh :=
    byteArrayReadU64_patch_u64 (ba := bs) (off := 8) (v := nSh) (by omega)
  have h2 : byteArrayReadU64 b2 128 = nMin :=
    byteArrayReadU64_patch_u64 (ba := b1) (off := 128) (v := nMin) (by omega)
  have h3 : byteArrayReadU64 b3 88 = nPend :=
    byteArrayReadU64_patch_u64 (ba := b2) (off := 88) (v := nPend) (by omega)
  have h4 : byteArrayReadU64 b4 112 = nReq :=
    byteArrayReadU64_patch_u64 (ba := b3) (off := 112) (v := nReq) (by omega)
  have h5 : byteArrayReadU64 b5 96 = nUnl :=
    byteArrayReadU64_patch_u64 (ba := b4) (off := 96) (v := nUnl) (by omega)
  have h6 : byteArrayReadU64 b6 120 = nCap :=
    byteArrayReadU64_patch_u64 (ba := b5) (off := 120) (v := nCap) (by omega)
  have f0 : byteArrayReadU32 b6 0 = byteArrayReadU32 bs 0 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide),
      wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide)]
  have f4 : byteArrayReadU32 b6 4 = byteArrayReadU32 bs 4 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide),
      wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide), wd_patch_u32_disj (by decide)]
  have f8 : byteArrayReadU64 b6 8 = nSh := by
    simp only [b6, b5, b4, b3, b2, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide),
      wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), h1]
  have f16 : byteArrayReadPubkey b6 16 = byteArrayReadPubkey bs 16 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide),
      wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide)]
  have f48 : byteArrayReadPubkey b6 48 = byteArrayReadPubkey bs 48 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide),
      wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide), wd_patch_pk_disj (by decide)]
  have f80 : byteArrayReadU64 b6 80 = byteArrayReadU64 bs 80 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide),
      wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide)]
  have f88 : byteArrayReadU64 b6 88 = nPend := by
    simp only [b6, b5, b4, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), h3]
  have f96 : byteArrayReadU64 b6 96 = nUnl := by
    simp only [b6, InsRecOff.exitCapPayout, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), h5]
  have f104 : byteArrayReadU64 b6 104 = byteArrayReadU64 bs 104 := by
    simp only [b6, b5, b4, b3, b2, b1, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, InsRecOff.minShares,
      InsRecOff.shares, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide),
      wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide)]
  have f112 : byteArrayReadU64 b6 112 = nReq := by
    simp only [b6, b5, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), h4]
  have f128 : byteArrayReadU64 b6 128 = nMin := by
    simp only [b6, b5, b4, b3, InsRecOff.exitCapPayout, InsRecOff.withdrawUnlockSlot,
      InsRecOff.withdrawRequestSlot, InsRecOff.pendingWithdrawShares, UInt64.reduceToNat]
    rw [wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide), wd_patch_u64_disj (by decide),
      wd_patch_u64_disj (by decide), h2]
  simp only [InsReceiptView.readBytes, InsReceiptView.magicOff, InsReceiptView.bucketOff,
    InsReceiptView.sharesOff, InsReceiptView.poolOff, InsReceiptView.ownerOff,
    InsReceiptView.depositSlotOff, InsReceiptView.pendingOff, InsReceiptView.unlockOff,
    InsReceiptView.startSlotOff, InsReceiptView.requestSlotOff, InsReceiptView.exitCapOff,
    InsReceiptView.minSharesOff, UInt64.reduceToNat]
  rw [f0, f4, f8, f16, f48, f80, f88, f96, f104, f112, h6, f128]

/-! ### Core Backward Extraction for Op 2 (`Withdraw`) -/

private abbrev wdMetas (pool receipt owner dex mkt dest mint vault token core : Pubkey)
    (w : WithdrawShape) : List TxAccMeta :=
  Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas
    pool receipt owner dex mkt dest mint vault token core w

private theorem withdraw_ok_extract {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler}
    (S : LocalTxSetup c ms sg ix pid) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hOk : insCpiOk c pid ms sg ix cpi = true) :
    ∃ pool receipt owner dex mkt dest mint vault tok core rest,
      ∃ (w : WithdrawShape)
        (_S10 : StrictInput.Prefix 10 c
          (wdMetas pool.key receipt.key owner.key dex.key mkt.key
            dest.key mint.key vault.key tok.key core.key w) sg ix pid)
        (sPost : SvmState),
      ms = pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault :: tok :: core :: rest ∧
      ms = wdMetas pool.key receipt.key owner.key dex.key mkt.key
        dest.key mint.key vault.key tok.key core.key w ∧
      InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) = .ok () sPost ∧
      WithdrawEnabled c
        (wdMetas pool.key receipt.key owner.key dex.key mkt.key
          dest.key mint.key vault.key tok.key core.key w) sg ix pid
        pool.key receipt.key owner.key dex.key mkt.key dest.key mint.key vault.key tok.key core.key ∧
      (∀ (j : Nat) (hj : j < ms.length), j < 2 →
        metaIsWritable ms (ms[j]'hj).key = true →
        ((withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key
          dest.key mint.key vault.key tok.key core.key sg ix w).apply c.acctOrEmpty
          (ms[j]'hj).key).data.size ≤ (S.slots.acct ⟨j, hj⟩).data.size →
        ((withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key
          dest.key mint.key vault.key tok.key core.key sg ix w).apply c.acctOrEmpty
          (ms[j]'hj).key).lamports ≠ 0 →
        (commitTx c ms sg sPost).accts (ms[j]'hj).key =
          some ((withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key
            dest.key mint.key vault.key tok.key core.key sg ix w).apply c.acctOrEmpty
            (ms[j]'hj).key)) ∧
      (insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1) = 0 →
        Contract.Encodes c ⟨pid, ms, sg⟩
          ((withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key dest.key
            mint.key vault.key tok.key core.key sg ix w).apply c.acctOrEmpty) sPost) := by
  let s0 := serializeTxWithCpi c ms sg ix pid cpi
  have hDisp := wd_dispatch_op2_eq (cpi := cpi) S hIx hOp
  unfold insCpiOk Contract.succeeded at hOk
  cases hRun : InsuranceModule.dispatch ACC_MEM_LO s0 with
  | err _ _ =>
    rw [show InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) =
      InsuranceModule.dispatch ACC_MEM_LO s0 from rfl, hRun] at hOk
    cases hOk
  | ok u s' =>
    cases u
    have hRunW : handleWithdraw ACC_MEM_LO s0 = .ok () s' := hDisp ▸ hRun
    have hv := S.bounds.valid_input_withCpi pid cpi
    have hLenSpec : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
    unfold handleWithdraw at hRunW
    obtain ⟨kind, sK, hPeek, hWdK⟩ := (bind_ok_iff ..).mp hRunW
    have hPeekEq : sK = s0 := by
      unfold peekPoolKind at hPeek
      rw [bind_ok hv.parseIxOnly_valid] at hPeek
      dsimp only at hPeek
      rw [bind_ok (by
        unfold AccountView.dataLen rawLoadU64
        rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
          .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)) s0)] at hPeek
      split at hPeek
      · simp [loadU8, rawLoadU8] at hPeek
        exact hPeek.2.symm
      · simp [Pure.pure, SolanaM.pure] at hPeek
        exact hPeek.2.symm
    subst hPeekEq
    unfold handleWithdrawK at hWdK
    rw [bind_ok hv.parseIxOnly_valid] at hWdK
    dsimp only at hWdK
    obtain ⟨hGe10, hWdK⟩ := SvmPeel.bind_require_ok hWdK
    have h10 : 10 ≤ ms.length := by
      have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe10)
      rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hLenSpec] at h1
    obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, hMsEq⟩ := wd_list_ge10 h10
    have hCursor (i : Nat) (hi : i < 9) :
        AccountView.nextCursor (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 =
          .ok (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (i + 1)) s0 :=
      hv.nextCursor_at (by omega)
    rw [bind_ok (hCursor 0 (by decide)), bind_ok (hCursor 1 (by decide)),
      bind_ok (hCursor 2 (by decide)), bind_ok (hCursor 3 (by decide)),
      bind_ok (hCursor 4 (by decide)), bind_ok (hCursor 5 (by decide)),
      bind_ok (hCursor 6 (by decide)), bind_ok (hCursor 7 (by decide)),
      bind_ok (hCursor 8 (by decide))] at hWdK
    have hNd (i : Nat) (hi : i < 10) :
        InsuranceModule.requireNonDup (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) s0 = .ok () s0 := by
      have hM : s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) = ABI.nonDupMarker :=
        (S.facts i (by omega)).marker
      exact (AccountView.requireNonDup_ok_iff ..).mpr ⟨hM, rfl⟩
    rw [bind_ok (hNd 0 (by decide)), bind_ok (hNd 1 (by decide)),
      bind_ok (hNd 2 (by decide)), bind_ok (hNd 3 (by decide)),
      bind_ok (hNd 4 (by decide)), bind_ok (hNd 5 (by decide)),
      bind_ok (hNd 6 (by decide)), bind_ok (hNd 7 (by decide)),
      bind_ok (hNd 8 (by decide)), bind_ok (hNd 9 (by decide))] at hWdK
    -- Build `WithdrawShape` matching `ms`
    let w : WithdrawShape :=
      ⟨pool.isWritable, receipt.isWritable, owner.isWritable, dex.isWritable, mkt.isWritable,
       dest.isWritable, mint.isWritable, vault.isWritable, tok.isWritable, core.isWritable, rest⟩
    have hMsW : ms = wdMetas pool.key receipt.key owner.key dex.key
        mkt.key dest.key mint.key vault.key tok.key core.key w := by
      rw [hMsEq]
      cases pool
      cases receipt
      cases owner
      cases dex
      cases mkt
      cases dest
      cases mint
      cases vault
      cases tok
      cases core
      rfl
    -- Build `StrictInput.Prefix 10`
    let S10 : StrictInput.Prefix 10 c
        (wdMetas pool.key receipt.key owner.key dex.key mkt.key
          dest.key mint.key vault.key tok.key core.key w) sg ix pid :=
      hMsW ▸ StrictInput.Prefix.ofLocal 10 S
    let wm := wdMetas pool.key receipt.key owner.key dex.key
      mkt.key dest.key mint.key vault.key tok.key core.key w
    let idx : WithdrawPos → Fin ms.length := fun q =>
      (withdrawIndex w q).cast (by
        rw [hMsW]
        simp [wdMetas, Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas, w])
    have hCurEq :
        (⟨fun i => match i with
          | .pool => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
          | .receipt => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (0 + 1)
          | .owner => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (1 + 1)
          | .dex => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (2 + 1)
          | .mkt => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + 1)
          | .dest => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (4 + 1)
          | .mint => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (5 + 1)
          | .vault => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (6 + 1)
          | .token => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (7 + 1)
          | .core => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (8 + 1),
          ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩,
          afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size⟩ :
            Query.Cursor WithdrawPos) = Query.slotCursor S.slots idx := by
      unfold Query.slotCursor TxBuilderAuto.ixSlice
      congr 1
      funext q
      cases q
      all_goals rfl
    change (withdrawAction kind).run InsuranceModule.getClockSlot
      ⟨fun i => match i with
        | .pool => accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
        | .receipt => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (0 + 1)
        | .owner => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (1 + 1)
        | .dex => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (2 + 1)
        | .mkt => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + 1)
        | .dest => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (4 + 1)
        | .mint => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (5 + 1)
        | .vault => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (6 + 1)
        | .token => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (7 + 1)
        | .core => accPtr ACC_MEM_LO (txAccSpecs c ms sg) (8 + 1),
        ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8, UInt64.ofNat ix.size⟩,
        afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size⟩ s0 = .ok () s' at hWdK
    rw [hCurEq] at hWdK
    have hClk := (fwd_clock_of InsuranceModule.getClockSlot) s0
      ⟨(by decide : 41 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩
      (by decide : STACK_MEM_HI.toNat % 8 = 0)
    have hTime : TxForward.TxExecState (fun _ => False) InsuranceModule.getClockSlot s0 c.slot _ :=
      hClk.1
    cases hEv : (withdrawAction kind).eval (Query.inputs c ms sg ix pid idx) c.slot with
    | error e =>
      obtain ⟨tErr, hErr⟩ := (withdrawAction kind).run_error (withdraw_bounded kind)
        (x := Query.inputs c ms sg ix pid idx) (p := Query.slotCursor S.slots idx)
        S.slots.ixSlice_len_toNat
        (Query.decodeSlots (t := s0) S.slots idx (fun q => S.nonDup (idx q))
          (Query.Update.memStackOr_of_mem_eq rfl))
        hTime.run hEv
      rw [hErr] at hWdK
      cases hWdK
    | ok res =>
      obtain ⟨rd, plan, fs₁, fs₂⟩ := res
      -- `withdraw_layout` guarantees pool data holds `totalShares` (offset 16 + 8 ≤ size),
      -- hence `poolKind` (offset 5) is in bounds and `peekPoolKind` read `(poolOf c pool.key).kind`.
      have hKindEq : kind = (poolOf c pool.key).kind := by
        have hSafe := (withdraw_layout kind) (Query.inputs c ms sg ix pid idx) c.slot rd plan fs₁ fs₂ hEv
        have hFit16 : ∀ w ∈ fs₁, w.1.toNat + 8 ≤ (c.acctOrEmpty pool.key).data.size := by
          have h := hSafe.2.2.2.1
          have hA0 : (Query.inputs c ms sg ix pid idx).acct (withdrawAction kind).first =
              c.acctOrEmpty pool.key := by
            change c.acctOrEmpty (ms[0]'(by omega)).key = c.acctOrEmpty pool.key
            exact congrArg c.acctOrEmpty (by simp [hMsEq])
          rwa [hA0] at h
        have hMem16 : (InsPoolOff.totalShares, plan.newTotSh) ∈ fs₁ := by
          have hF1 := ((Query.CpiUpdate2.eval_ok (withdrawAction kind) ..).mp hEv).2.2.2.1
          rw [← hF1]
          exact List.Mem.head _
        have hSz24 : InsPoolOff.totalShares.toNat + 8 ≤ (c.acctOrEmpty pool.key).data.size :=
          hFit16 _ hMem16
        have hFit : InsPoolOff.poolKind.toNat < (c.acctOrEmpty pool.key).data.size := by
          have : InsPoolOff.poolKind.toNat = 5 := rfl
          have : InsPoolOff.totalShares.toNat = 16 := rfl
          omega
        unfold peekPoolKind at hPeek
        rw [bind_ok hv.parseIxOnly_valid] at hPeek
        dsimp only at hPeek
        rw [bind_ok (by
          unfold AccountView.dataLen rawLoadU64
          rfl : AccountView.dataLen (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) s0 =
            .ok (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)) s0)] at hPeek
        have hGe1 : UInt64.ofNat (txAccSpecs c ms sg).length ≥ 1 := by
          rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hv.lenLt64, hLenSpec]
          have : (1 : UInt64).toNat = 1 := rfl
          omega
        have hDL : (s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset)).toNat =
            (c.acctOrEmpty pool.key).data.size := by
          have h1 : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) =
              UInt64.ofNat (c.acctOrEmpty (ms[0]'(by omega)).key).data.size := (S.facts 0 (by omega)).dataLen
          have hLt : (c.acctOrEmpty (ms[0]'(by omega)).key).data.size < 2 ^ 64 := by
            have := S.bounds.2.1 (ms[0]'(by omega)) (List.getElem_mem (by omega))
            omega
          have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
          rw [h1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt, hK0]
        have hGt : s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0 + ABI.accDataLenOffset) >
            InsPoolOff.poolKind := by
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hDL]
          exact hFit
        simp only [decide_eq_true hGe1, decide_eq_true hGt, Bool.and_self, ↓reduceIte,
          loadU8, rawLoadU8] at hPeek
        have hRd : s0.readU8 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) +
            InsPoolOff.poolKind) = byteArrayRead (c.acctOrEmpty pool.key).data InsPoolOff.poolKind.toNat := by
          have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
          have hAcct0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key :=
            congrArg c.acctOrEmpty hK0
          have h1 := (S.facts 0 (by omega)).readU8 InsPoolOff.poolKind (by
            rw [hAcct0]
            have : InsPoolOff.poolKind.toNat = 5 := rfl
            omega)
          rw [hAcct0] at h1
          exact h1
        have hV := (SvmStep.ok.inj hPeek).1
        rw [← hV]
        exact hRd
      subst hKindEq
      have hInEq : Query.inputs c ms sg ix pid idx =
          withdrawInput c pid pool.key receipt.key owner.key dex.key mkt.key dest.key mint.key
            vault.key tok.key core.key sg ix w := by
        have hKeyEq : ∀ q, (ms[(idx q).val]'(idx q).isLt).key =
            (wm[(withdrawIndex w q).val]'(withdrawIndex w q).isLt).key := by
          intro q
          cases q
          all_goals simp [idx, withdrawIndex, hMsEq, wm,
            Percolator.Verify.PromiseInsBufDelayedExitFwd.withdrawMetas, w]
        have hMW : metaIsWritable ms = metaIsWritable wm := congrArg metaIsWritable hMsW
        unfold withdrawInput
        unfold Query.inputs
        dsimp only
        congr 1
        · funext i
          exact hKeyEq i
        · funext i
          exact congrArg c.acctOrEmpty (hKeyEq i)
        · funext i
          rw [hMW]
          exact congrArg (metaIsWritable wm) (hKeyEq i)
        · funext i
          exact congrArg (fun k => decide (k ∈ sg)) (hKeyEq i)
      have hEvW : (withdrawAction (poolOf c pool.key).kind).eval
          (withdrawInput c pid pool.key receipt.key owner.key dex.key mkt.key dest.key mint.key
            vault.key tok.key core.key sg ix w) c.slot = .ok (rd, plan, fs₁, fs₂) := by
        rw [← hInEq]
        exact hEv
      obtain ⟨hEn, hEq⟩ := (withdraw_eval_ok_iff S10 (rd, plan, fs₁, fs₂)).mp hEvW
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hEq
      obtain ⟨hToMid, hMidEnc⟩ := (withdrawAction (poolOf c pool.key).kind).run_to_mid_state
        (withdraw_layout _) (withdraw_bounded _) S.slots idx (fun q => S.nonDup (idx q))
        (st := s0) rfl c.slot hTime hEv
      rw [hToMid] at hWdK
      have hAfterEq : (withdrawAction (poolOf c pool.key).kind).after =
          withdrawAfter (poolOf c pool.key).kind := rfl
      rw [hAfterEq] at hWdK
      have hIdx0 : (idx .pool).val = 0 := rfl
      have hIdx1 : (idx .receipt).val = 1 := rfl
      have hMidEq :
          (withdrawAction (poolOf c pool.key).kind).midState S.slots idx
            (SvmStep.state (InsuranceModule.getClockSlot s0))
            (withdrawPoolWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
              vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
              mkt.key dest.key vault.key tok.key ix wm)).words
            (withdrawReceiptWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
              vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
              mkt.key dest.key vault.key tok.key ix wm)).words =
          Contract.writeWords (S.slots.dataPtr 1)
            (Contract.writeWords (S.slots.dataPtr 0)
              (SvmStep.state (InsuranceModule.getClockSlot s0))
              (withdrawPoolWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
                vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
                mkt.key dest.key vault.key tok.key ix wm)).words)
            (withdrawReceiptWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
              vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
              mkt.key dest.key vault.key tok.key ix wm)).words := by
        dsimp only [Query.CpiUpdate2.midState, withdrawAction]
        rw [hIdx0, hIdx1]
      rw [hMidEq] at hMidEnc hWdK
      have hMidEnc' : Contract.Encodes c ⟨pid, ms, sg⟩
          ((withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key dest.key
            mint.key vault.key tok.key core.key sg ix w).apply c.acctOrEmpty)
          (Contract.writeWords (S.slots.dataPtr 1)
            (Contract.writeWords (S.slots.dataPtr 0)
              (SvmStep.state (InsuranceModule.getClockSlot s0))
              (withdrawPoolWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
                vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
                mkt.key dest.key vault.key tok.key ix wm)).words)
            (withdrawReceiptWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
              vault.key tok.key ix wm) c.slot (withdrawPlanOf c pool.key receipt.key dex.key
              mkt.key dest.key vault.key tok.key ix wm)).words) := by
        simpa only [hInEq] using hMidEnc
      have hClkFr := dep_getClockSlot_frame (s := s0) rfl hTime.run
      have hIdxProps : idx .pool = ⟨0, by omega⟩ ∧ idx .receipt = ⟨1, by omega⟩ ∧
          idx .owner = ⟨2, by omega⟩ ∧ idx .dex = ⟨3, by omega⟩ ∧ idx .mkt = ⟨4, by omega⟩ ∧
          idx .dest = ⟨5, by omega⟩ ∧ idx .mint = ⟨6, by omega⟩ ∧ idx .vault = ⟨7, by omega⟩ ∧
          idx .token = ⟨8, by omega⟩ ∧ idx .core = ⟨9, by omega⟩ := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hPoolSz0 : InsPoolOff.size.toNat ≤ (S.slots.acct ⟨0, by omega⟩).data.size := by
        have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
        have hA0 : S.slots.acct ⟨0, by omega⟩ = c.acctOrEmpty pool.key := congrArg c.acctOrEmpty hK0
        rw [hA0]
        exact hEn.poolSize
      have hSafe := (withdraw_layout (poolOf c pool.key).kind) (Query.inputs c ms sg ix pid idx) c.slot
        _ _ _ _ hEv
      refine ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, w, S10, s',
        hMsEq, hMsW, rfl, hEn, ?_, ?_⟩
      · intro j hj hj2 hW hDataLe hLiveJ
        exact wd_midState_commit_slot S h10 idx hIdxProps hClkFr.1 hClkFr.2 hPoolSz0
          hSafe.2.2.2.1 hSafe.2.2.2.2.2.2 hMidEnc' hWdK j hj hj2 hW hDataLe hLiveJ
      · intro hPay0
        have hPlanPay : (withdrawPlanOf c pool.key receipt.key dex.key mkt.key dest.key vault.key
            tok.key ix wm).payout = 0 := by
          have hP : (withdrawPlanOf c pool.key receipt.key dex.key mkt.key dest.key vault.key
              tok.key ix wm).payout = withdrawPayout c pool.key receipt.key mkt.key ix := rfl
          rw [hP, wd_payout_eq, hPay0]
        unfold withdrawAfter at hWdK
        dsimp only at hWdK
        have hNotGt : ¬ ((withdrawPlanOf c pool.key receipt.key dex.key mkt.key dest.key
            vault.key tok.key ix wm).payout > 0) := by
          rw [hPlanPay]
          decide
        rw [ite_eq_right hNotGt] at hWdK
        simp only [log64, sysLog64] at hWdK
        obtain ⟨_, hS'Eq⟩ := SvmStep.ok.inj hWdK
        have hMemEq := congrArg SvmState.mem hS'Eq.symm
        dsimp only at hMemEq
        exact hMidEnc'.of_mem_eq hMemEq

/-! ### Public Theorems: `WithdrawCashOnlyAndBounds` & `WithdrawRejectsInvalidCall` -/

theorem withdraw_cash_only_and_bounds : WithdrawCashOnlyAndBounds := by
  intro c pid ms sg ix cpi S hLive hIx hOp hOk
  obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, w, S10, sPost,
    hMsEq, hMsW, hRun, hEn, hCommitSlot, hZeroEnc⟩ := withdraw_ok_extract S hIx hOp hOk
  let wm := wdMetas pool.key receipt.key owner.key dex.key
    mkt.key dest.key mint.key vault.key tok.key core.key w
  have hPayEq : withdrawPayout c pool.key receipt.key mkt.key ix =
      insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1) :=
    wd_payout_eq c pool.key receipt.key mkt.key ix
  have hCashEq : withdrawCash c pool.key mkt.key = insWithdrawCash c pool.key mkt.key :=
    wd_cash_eq c pool.key mkt.key
  have hBurnLeTot : (byteArrayReadU64 ix 1).toNat ≤
      (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat :=
    UInt64.le_iff_toNat_le.mp (UInt64.le_trans hEn.reqLeShares hEn.sharesLeTotal)
  have hLiveLeCash : floorMulDivNat (byteArrayReadU64 ix 1).toNat
      (insWithdrawCash c pool.key mkt.key).toNat
      (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat ≤
      (insWithdrawCash c pool.key mkt.key).toNat := by
    rw [wd_floorMulDiv_eq]
    exact floorMulDiv_le_right _ _ _ hBurnLeTot
  have hLiveU64ToNat : (UInt64.ofNat (floorMulDivNat (byteArrayReadU64 ix 1).toNat
      (insWithdrawCash c pool.key mkt.key).toNat
      (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat)).toNat =
      floorMulDivNat (byteArrayReadU64 ix 1).toNat
        (insWithdrawCash c pool.key mkt.key).toNat
        (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt hLiveLeCash (insWithdrawCash c pool.key mkt.key).toNat_lt)]
  have hPayLeLive : (insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1)).toNat ≤
      floorMulDivNat (byteArrayReadU64 ix 1).toNat
        (insWithdrawCash c pool.key mkt.key).toNat
        (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat := by
    unfold insWithdrawPayout
    dsimp only
    let lv : UInt64 := UInt64.ofNat (floorMulDivNat (byteArrayReadU64 ix 1).toNat
      (insWithdrawCash c pool.key mkt.key).toNat
      (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat)
    let cp : UInt64 :=
      if (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).delay > 0 then
        UInt64.ofNat (floorMulDivNat (byteArrayReadU64 ix 1).toNat
          (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).exitCap.toNat
          (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pending.toNat)
      else 0xFFFFFFFFFFFFFFFF
    change (if lv ≤ cp then lv else cp).toNat ≤ _
    by_cases hLe : lv ≤ cp
    · simp only [hLe, ↓reduceIte]
      exact Nat.le_of_eq hLiveU64ToNat
    · simp only [hLe, ↓reduceIte]
      have hGt : cp.toNat < lv.toNat := by
        have hN : ¬ (lv.toNat ≤ cp.toNat) := fun h => hLe (UInt64.le_iff_toNat_le.mpr h)
        omega
      have hEq : lv.toNat = floorMulDivNat (byteArrayReadU64 ix 1).toNat
          (insWithdrawCash c pool.key mkt.key).toNat
          (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat := hLiveU64ToNat
      omega
  have hPayLeCash : insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1) ≤
      insWithdrawCash c pool.key mkt.key :=
    UInt64.le_iff_toNat_le.mpr (Nat.le_trans hPayLeLive hLiveLeCash)
  have hInstant : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).delay = 0 →
      (insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1)).toNat =
        floorMulDivNat (byteArrayReadU64 ix 1).toNat
          (insWithdrawCash c pool.key mkt.key).toNat
          (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat := by
    intro hD0
    have hI := withdraw_payout_instant (c := c) (pool := pool.key) hD0 receipt.key mkt.key ix
    rw [← hPayEq, hI]
    unfold withdrawLivePayout
    simp only [hCashEq, ← wd_floorMulDiv_eq]
    exact hLiveU64ToNat
  have hMinPay : 17 ≤ ix.size →
      byteArrayReadU64 ix 9 ≤ insWithdrawPayout c pool.key receipt.key mkt.key (byteArrayReadU64 ix 1) := by
    intro h17
    have hM := hEn.minPayoutOk
    rw [withdrawMinPayout, ite_eq_left h17, hPayEq] at hM
    exact hM
  have hRatio := wd_staying_lp_ratio hBurnLeTot hPayLeLive
  let loc := withdrawLocalContract c pid pool.key receipt.key owner.key dex.key mkt.key dest.key
    mint.key vault.key tok.key core.key sg ix w
  have hPoolLive : (c.acctOrEmpty pool.key).lamports ≠ 0 := by
    cases hLk : c.accts pool.key with
    | none =>
      have hSz := hEn.poolSize
      simp [Chain.acctOrEmpty, hLk, InsPool.size] at hSz
    | some a =>
      have hWr : metaIsWritable ms pool.key = true := hMsW ▸ hEn.wrPool
      simpa [Chain.acctOrEmpty, hLk] using hLive pool.key hWr a hLk
  have hRecLive : (c.acctOrEmpty receipt.key).lamports ≠ 0 := by
    cases hLk : c.accts receipt.key with
    | none =>
      have hSz := hEn.recSize
      simp [Chain.acctOrEmpty, hLk, InsReceipt.size] at hSz
    | some a =>
      have hWr : metaIsWritable ms receipt.key = true := hMsW ▸ hEn.wrRec
      simpa [Chain.acctOrEmpty, hLk] using hLive receipt.key hWr a hLk
  let wp := withdrawPlanOf c pool.key receipt.key dex.key mkt.key dest.key vault.key tok.key ix wm
  have hAppEq :
      loc.apply c.acctOrEmpty pool.key =
        { c.acctOrEmpty pool.key with
          data := patch (c.acctOrEmpty pool.key).data InsPoolOff.totalShares.toNat
            (u64ToLeBytes wp.newTotSh) } ∧
      loc.apply c.acctOrEmpty receipt.key =
        { c.acctOrEmpty receipt.key with
          data :=
            let b1 := patch (c.acctOrEmpty receipt.key).data InsRecOff.shares.toNat (u64ToLeBytes wp.newRecSh)
            let b2 := patch b1 InsRecOff.minShares.toNat (u64ToLeBytes wp.newMin)
            let b3 := patch b2 InsRecOff.pendingWithdrawShares.toNat (u64ToLeBytes wp.newPending)
            let b4 := patch b3 InsRecOff.withdrawRequestSlot.toNat (u64ToLeBytes wp.newReqSlot)
            let b5 := patch b4 InsRecOff.withdrawUnlockSlot.toNat (u64ToLeBytes wp.newUnlock)
            patch b5 InsRecOff.exitCapPayout.toNat (u64ToLeBytes wp.newCap) } ∧
      (∀ k, k ≠ pool.key → k ≠ receipt.key → loc.apply c.acctOrEmpty k = c.acctOrEmpty k) := by
    have hEv := (withdraw_eval_ok_iff S10 _).mpr ⟨hEn, rfl⟩
    unfold loc withdrawLocalContract Query.CpiUpdate2.localModel
    rw [hEv]
    unfold Query.CpiUpdate2.localContract
    dsimp only [withdrawAction]
    have hk0 : (withdrawInput c pid pool.key receipt.key owner.key dex.key mkt.key dest.key
        mint.key vault.key tok.key core.key sg ix w).key .pool = pool.key := rfl
    have hk1 : (withdrawInput c pid pool.key receipt.key owner.key dex.key mkt.key dest.key
        mint.key vault.key tok.key core.key sg ix w).key .receipt = receipt.key := rfl
    rw [hk0, hk1]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Contract.apply]
      rw [wd_words_apply_other _ _ hEn.poolNeRec]
      have hW : (withdrawPoolWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
          vault.key tok.key ix wm) c.slot wp).words = [(InsPoolOff.totalShares, wp.newTotSh)] := rfl
      rw [hW]
      simp [Contract.words, Contract.apply]
    · simp only [Contract.apply]
      have hW2 : (withdrawReceiptWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
          vault.key tok.key ix wm) c.slot wp).words =
          [(InsRecOff.shares, wp.newRecSh), (InsRecOff.minShares, wp.newMin),
           (InsRecOff.pendingWithdrawShares, wp.newPending),
           (InsRecOff.withdrawRequestSlot, wp.newReqSlot),
           (InsRecOff.withdrawUnlockSlot, wp.newUnlock),
           (InsRecOff.exitCapPayout, wp.newCap)] := rfl
      rw [hW2]
      have hW1 : (withdrawPoolWrites (withdrawReadOf c pool.key receipt.key dex.key mkt.key dest.key
          vault.key tok.key ix wm) c.slot wp).words = [(InsPoolOff.totalShares, wp.newTotSh)] := rfl
      rw [hW1]
      simp [Contract.words, Contract.apply, hEn.poolNeRec.symm]
    · intro k hkP hkR
      simp only [Contract.apply]
      rw [wd_words_apply_other _ _ hkR, wd_words_apply_other _ _ hkP]
  have h10 : 10 ≤ ms.length := by
    rw [hMsEq]
    simp
  have hK0 : (ms[0]'(by omega)).key = pool.key := by simp [hMsEq]
  have hK1 : (ms[1]'(by omega)).key = receipt.key := by simp [hMsEq]
  have hCommitRun : (runInsCpi c pid ms sg ix cpi).accts = (commitTx c ms sg sPost).accts := by
    unfold runInsCpi executeChainTxnWithCpi
    dsimp only
    rw [hRun]
  have hPoolPost : (runInsCpi c pid ms sg ix cpi).accts pool.key =
      some (loc.apply c.acctOrEmpty pool.key) := by
    rw [hCommitRun, ← hK0]
    exact hCommitSlot 0 (by omega) (by simp) (hK0 ▸ hMsW ▸ hEn.wrPool)
      (by
        change (loc.apply c.acctOrEmpty (ms[0]'(by omega)).key).data.size ≤
          (c.acctOrEmpty (ms[0]'(by omega)).key).data.size
        rw [hK0, hAppEq.1, patch_size]
        exact Nat.le_refl _)
      (by
        rw [hK0, hAppEq.1]
        exact hPoolLive)
  have hRecPost : (runInsCpi c pid ms sg ix cpi).accts receipt.key =
      some (loc.apply c.acctOrEmpty receipt.key) := by
    rw [hCommitRun, ← hK1]
    exact hCommitSlot 1 (by omega) (by simp) (hK1 ▸ hMsW ▸ hEn.wrRec)
      (by
        change (loc.apply c.acctOrEmpty (ms[1]'(by omega)).key).data.size ≤
          (c.acctOrEmpty (ms[1]'(by omega)).key).data.size
        rw [hK1, hAppEq.2.1, patch_size, patch_size, patch_size, patch_size, patch_size, patch_size]
        exact Nat.le_refl _)
      (by
        rw [hK1, hAppEq.2.1]
        exact hRecLive)
  have hPoolView : InsPoolView.readBytes (loc.apply c.acctOrEmpty pool.key).data =
      withdrawnPool (byteArrayReadU64 ix 1) (InsPoolView.readBytes (c.acctOrEmpty pool.key).data) := by
    rw [hAppEq.1]
    exact wd_patch_poolView (bs := (c.acctOrEmpty pool.key).data) (newTot := wp.newTotSh) hEn.poolSize
  have hRecView : InsReceiptView.readBytes (loc.apply c.acctOrEmpty receipt.key).data =
      withdrawnReceipt (InsPoolView.readBytes (c.acctOrEmpty pool.key).data) (byteArrayReadU64 ix 1)
        (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data) := by
    rw [hAppEq.2.1]
    rw [wd_patch_recView (bs := (c.acctOrEmpty receipt.key).data)
      (nSh := wp.newRecSh) (nMin := wp.newMin) (nPend := wp.newPending)
      (nReq := wp.newReqSlot) (nUnl := wp.newUnlock) (nCap := wp.newCap) hEn.recSize]
    by_cases hd : (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).delay > 0
    · simp only [wp, withdrawPlanOf, mkWithdrawPlan, withdrawReadOf, withdrawCapLimit,
        withdrawnReceipt, wd_floorMulDiv_eq]
      have hd' : (poolOf c pool.key).delay > 0 := hd
      simp only [hd, hd', ↓reduceIte]
      rfl
    · simp only [wp, withdrawPlanOf, mkWithdrawPlan, withdrawReadOf, withdrawCapLimit,
        withdrawnReceipt, wd_floorMulDiv_eq]
      have hd' : ¬ ((poolOf c pool.key).delay > 0) := hd
      simp only [hd, hd', ↓reduceIte]
      rfl
  refine ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest,
    loc.apply c.acctOrEmpty pool.key, loc.apply c.acctOrEmpty receipt.key,
    hMsEq, hEn.ixLen, hEn.ownerSigned,
    ⟨hEn.poolOwner, hEn.poolSize, hEn.poolMagic, hEn.poolCore.symm, hEn.poolDexEq.symm,
      hEn.poolMkt.symm, hEn.poolMintEq.symm⟩,
    ⟨hEn.recOwner, hEn.recSize, hEn.recMagic, hEn.recPool, hEn.recAuth⟩,
    hEn.reqPos, hEn.reqLeShares, hEn.sharesLeTotal, hEn.cooldownOk, hEn.delayOk,
    hPayLeLive, hPayLeCash, hInstant, hMinPay, hRatio,
    hPoolPost, hRecPost, hPoolView, hRecView, ?_⟩
  intro hPay0 k hkP hkR
  have hCommit : (runInsCpi c pid ms sg ix cpi).accts = loc.commit ⟨pid, ms, sg⟩ c :=
    hCommitRun.trans (Contract.commit_eq (hZeroEnc hPay0))
  rw [hCommit]
  exact wd_commit_unchanged_of_apply hLive (hAppEq.2.2 k hkP hkR)

theorem withdraw_rejects_invalid_call : WithdrawRejectsInvalidCall := by
  intro c pid pool receipt owner dex mkt dest mint vault tok core rest sg ix cpi
  dsimp only
  intro S hIx hOp hBad
  refine wd_insCpiOk_false_of_not_ok fun s' hRun => ?_
  have hOk : insCpiOk c pid (pool :: receipt :: owner :: dex :: mkt :: dest :: mint :: vault ::
      tok :: core :: rest) sg ix cpi = true := by
    simp [insCpiOk, Contract.succeeded, hRun]
  obtain ⟨p1, r1, o1, d1, m1, ds1, mi1, v1, t1, co1, rs1, w, S10, _, hMs, _, _, hEn, _, _⟩ :=
    withdraw_ok_extract S hIx hOp hOk
  cases hMs
  have hU64NotLe {a b : UInt64} (hLe : a ≤ b) (hGt : b < a) : False := by
    have := UInt64.le_iff_toNat_le.mp hLe
    have := UInt64.lt_iff_toNat_lt.mp hGt
    omega
  rcases hBad with hNoSg | hOwnNe | hShGt | ⟨hNe9, hLt17⟩ | ⟨_, hB0 | hBGt⟩ | ⟨hGe17, hPayLtMin⟩ |
      ⟨hCdPos, hCdLt⟩ | ⟨hDPos, hP0 | ⟨_, hBGtP⟩ | hUnlLt⟩
  · exact hNoSg hEn.ownerSigned
  · exact hOwnNe hEn.recAuth
  · exact hU64NotLe hEn.sharesLeTotal hShGt
  · rcases hEn.ixLen with h9 | h17
    · exact hNe9 h9
    · omega
  · have hPos := hEn.reqPos
    change 0 < byteArrayReadU64 ix 1 at hPos
    rw [hB0] at hPos
    exact absurd hPos (by decide)
  · exact hU64NotLe hEn.reqLeShares hBGt
  · have hM := hEn.minPayoutOk
    rw [withdrawMinPayout, ite_eq_left hGe17, wd_payout_eq] at hM
    exact hU64NotLe hM hPayLtMin
  · have hOkCd := hEn.cooldownOk hCdPos
    change (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).depositSlot.toNat +
      (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).cooldown.toNat ≤ c.slot.toNat at hOkCd
    omega
  · have hDel := hEn.delayOk hDPos
    change 0 < (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).pending ∧ _ at hDel
    rw [hP0] at hDel
    exact absurd hDel.1 (by decide)
  · exact hU64NotLe (hEn.delayOk hDPos).2.1 hBGtP
  · exact hU64NotLe (hEn.delayOk hDPos).2.2 hUnlLt

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
