import Percolator.Reward.Proofs.RewardCrossGuards
import Percolator.Reward.Proofs.RewardStartFundedStep

/-!
# Percolator.Reward.Proofs.RewardStartFundedFwd

Core-free symbolic forward execution of fee-funded Op 1 (`StartEpoch`) under a credit CPI handler
`fundedCreditCpi avail` in `.committed` mode (`linked = [pubkeyToBytes percProg]`), proving
`RewardFundedStartStep`, exact `cfg' / ep' / qv'` post-state readbacks, and an exact 3-account
frame outside `{cfgKey, epKey, qVault}`. ZERO `Percolator.Core` imports!
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveCpiFwd LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.HandlerContract LeanSVM.Verify.CalleeLinkDepth
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit

/-- Direct credit CPI handler for `cpiClaimReward`: credits `quoteVault` (`infos[5]`) by `avail`
    and leaves all other memory untouched. -/
def fundedCreditCpi (avail : UInt64) : VerifyCpiHandler := fun mem inv =>
  match inv.infos[5]? with
  | some qv => (0, memWriteU64 mem (qv.dataPtr + 64) (memReadU64 mem (qv.dataPtr + 64) + avail))
  | none => (1, mem)

private def mkCreditInfo (s : SvmState) (p acc : Ptr) : CpiAccountInfo :=
  { infoPtr := p, keyPtr := keyPtr acc, lamportsPtr := acc + ABI.accLamportsOffset,
    dataLen := s.readU64 (acc + ABI.accDataLenOffset), dataPtr := dataPtr acc,
    ownerPtr := ownerPtr acc, isSigner := s.mem (acc + ABI.accIsSignerOffset) != 0,
    isWritable := s.mem (acc + ABI.accIsWritableOffset) != 0 }

private theorem mem_of_mem_zipIdx {α : Type _} :
    ∀ (l : List α) (n : Nat) {a : α} {idx : Nat}, (a, idx) ∈ l.zipIdx n → a ∈ l
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | x :: xs, n, a, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with hEq | hTail
    · cases hEq
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx xs (n + 1) hTail)

private theorem mem_infos_of_mem_active {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {info : CpiAccountInfo} (hIn : info ∈ cpiActiveInfos mem inv) : info ∈ inv.infos := by
  unfold cpiActiveInfos at hIn
  obtain ⟨⟨a, idx⟩, hZip, hOpt⟩ := List.mem_filterMap.mp hIn
  dsimp only at hOpt
  split at hOpt
  · cases hOpt
    exact mem_of_mem_zipIdx inv.infos 0 hZip
  · cases hOpt

private theorem cpi_credit_info_props {c : Chain} {rewPid percProg cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {qv0 : ChainAcct} {s sBuf : SvmState}
    {buf : Ptr} {inv : CpiInvocation} {propMem : UInt64 → UInt8}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg)
      [] startEpochIx rewPid)
    (hLkQv : c.accts qVault = some qv0) (hQvSz : qv0.data.size = 165)
    (hMaxLen : ∀ j (hj : j < 10),
      (S.slots.acct ⟨j, by
        rw [show (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
          splTokenProgId percProg).length = 10 from rfl]
        exact hj⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x)
    (hAboveBuf : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sBuf.mem x = S.slots.sPre.mem x)
    (hPropOut : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x → propMem x = sBuf.mem x)
    (hDecInfos : decodeCpiInfos sBuf.mem (buf + 152) 7 = inv.infos)
    (hInvInfos : inv.infos =
      [mkCreditInfo s (buf + 152) (S.slots.slotPtr 2),
       mkCreditInfo s (buf + 152 + 56) (S.slots.slotPtr 3),
       mkCreditInfo s (buf + 152 + 112) (S.slots.slotPtr 4),
       mkCreditInfo s (buf + 152 + 168) (S.slots.slotPtr 5),
       mkCreditInfo s (buf + 152 + 224) (S.slots.slotPtr 6),
       mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7),
       mkCreditInfo s (buf + 152 + 336) (S.slots.slotPtr 8)]) :
    (∀ info ∈ cpiActiveInfos sBuf.mem inv,
      memReadU64 propMem info.lamportsPtr = memReadU64 sBuf.mem info.lamportsPtr ∧
      memReadU64 propMem (info.infoPtr + 16) = memReadU64 sBuf.mem (info.infoPtr + 16) ∧
      memReadU64 propMem (info.lamportsPtr + 8) = memReadU64 sBuf.mem (info.lamportsPtr + 8) ∧
      memEq32Across propMem sBuf.mem info.ownerPtr info.ownerPtr = true) ∧
    (∀ info ∈ cpiActiveInfos sBuf.mem inv,
      memReadU64 sBuf.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen = memReadU64 sBuf.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId percProg).length = 10 := rfl
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat :=
    (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  let i0 := mkCreditInfo s (buf + 152) (S.slots.slotPtr 2)
  let i1 := mkCreditInfo s (buf + 152 + 56) (S.slots.slotPtr 3)
  let i2 := mkCreditInfo s (buf + 152 + 112) (S.slots.slotPtr 4)
  let i3 := mkCreditInfo s (buf + 152 + 168) (S.slots.slotPtr 5)
  let i4 := mkCreditInfo s (buf + 152 + 224) (S.slots.slotPtr 6)
  let i5 := mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7)
  let i6 := mkCreditInfo s (buf + 152 + 336) (S.slots.slotPtr 8)
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hI7
  rw [hA7, hQvSz] at hI7
  have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hIn7 (x : Ptr) (hx : inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x) :
      inSlotFull (S.slots.slotPtr 7) (S.slots.acct ⟨7, by omega⟩).data.size x := by
    unfold inSpan at hx
    unfold inSlotFull inSpanNat
    rw [hA7, hQvSz]
    omega
  have hDisjHdr (j : Nat) (hj : j < 10) (x : Ptr) (hx : inSpanNat (S.slots.slotPtr j) 88 x) :
      ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x := by
    intro hIn
    by_cases hEq : j = 7
    · subst hEq
      unfold inSpanNat at hx
      unfold inSpan at hIn
      omega
    · exact slot_inSlotFull_disjoint S (by omega) (by omega) hEq (by
        unfold inSlotFull inSpanNat
        unfold inSpanNat at hx
        omega) (hIn7 x hIn)
  have hDisjBuf (x : Ptr) (hx : x.toNat < STACK_MEM_HI.toNat) :
      ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x := by
    intro hIn
    unfold inSpan at hIn
    omega
  have hInfoMemEq (info : CpiAccountInfo) (hIn : info ∈ cpiActiveInfos sBuf.mem inv) :
      memReadU64 propMem info.lamportsPtr = memReadU64 sBuf.mem info.lamportsPtr ∧
      memReadU64 propMem (info.infoPtr + 16) = memReadU64 sBuf.mem (info.infoPtr + 16) ∧
      memReadU64 propMem (info.lamportsPtr + 8) = memReadU64 sBuf.mem (info.lamportsPtr + 8) ∧
      memEq32Across propMem sBuf.mem info.ownerPtr info.ownerPtr = true := by
    have hMem7 : info ∈ [i0, i1, i2, i3, i4, i5, i6] := hInvInfos ▸ mem_infos_of_mem_active hIn
    have hForJ (j : Nat) (hj : j < 10) (ip : Ptr) (hIpLo : buf.toNat ≤ ip.toNat)
        (hIpHi : ip.toNat + 56 ≤ buf.toNat + 632) :
        memReadU64 propMem (S.slots.slotPtr j + ABI.accLamportsOffset) =
          memReadU64 sBuf.mem (S.slots.slotPtr j + ABI.accLamportsOffset) ∧
        memReadU64 propMem (ip + 16) = memReadU64 sBuf.mem (ip + 16) ∧
        memReadU64 propMem (S.slots.slotPtr j + ABI.accLamportsOffset + 8) =
          memReadU64 sBuf.mem (S.slots.slotPtr j + ABI.accLamportsOffset + 8) ∧
        memEq32Across propMem sBuf.mem (ownerPtr (S.slots.slotPtr j)) (ownerPtr (S.slots.slotPtr j)) =
          true := by
      have hLo := hSlotLo j hj
      have hHi := hSlotHi j hj
      have hL72 : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hL80 : (S.slots.slotPtr j + ABI.accLamportsOffset + 8).toNat = (S.slots.slotPtr j).toNat + 80 := by
        rw [u64_add_toNat_noWrap (b := 8) (by omega), hL72, h8]
      have hO40 : (ownerPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 40 :=
        u64_add_ofNat_toNat_noWrap (k := 40) (by omega)
      have hIp16 : (ip + 16).toNat = ip.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
      have hEqU64 {p : Ptr} (hp : p.toNat + 8 < 2 ^ 64)
          (hOut : ∀ x, inSpan p 8 x → propMem x = sBuf.mem x) :
          memReadU64 propMem p = memReadU64 sBuf.mem p :=
        readU64_eq_of_memEqRange (s1 := { sBuf with mem := propMem }) (s2 := sBuf) (Nat.le_of_lt hp)
          (fun x hx => hOut x hx)
      refine ⟨hEqU64 (by omega) fun x hx => hPropOut x (hDisjHdr j hj x (by
          unfold inSpan at hx
          unfold inSpanNat
          omega)),
        hEqU64 (by omega) fun x hx => hPropOut x (hDisjBuf x (by
          unfold inSpan at hx
          omega)),
        hEqU64 (by omega) fun x hx => hPropOut x (hDisjHdr j hj x (by
          unfold inSpan at hx
          unfold inSpanNat
          omega)), ?_⟩
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hAg : ∀ k < 32, propMem (ownerPtr (S.slots.slotPtr j) + UInt64.ofNat k) =
          sBuf.mem (ownerPtr (S.slots.slotPtr j) + UInt64.ofNat k) := fun k hk =>
        hPropOut _ (hDisjHdr j hj _ (by
          unfold inSpanNat
          rw [u64_add_ofNat_toNat_noWrap (by omega)]
          omega))
      unfold memEq32Across
      have hW (off : UInt64) (ho : off.toNat + 8 ≤ 32) :
          memReadU64 propMem (ownerPtr (S.slots.slotPtr j) + off) =
            memReadU64 sBuf.mem (ownerPtr (S.slots.slotPtr j) + off) := by
        have hP : (ownerPtr (S.slots.slotPtr j) + off).toNat = (ownerPtr (S.slots.slotPtr j)).toNat + off.toNat :=
          u64_add_toNat_noWrap (by omega)
        exact hEqU64 (by omega) fun x hx => hPropOut x (hDisjHdr j hj x (by
          unfold inSpan at hx
          unfold inSpanNat
          omega))
      have hW0 : memReadU64 propMem (ownerPtr (S.slots.slotPtr j)) =
          memReadU64 sBuf.mem (ownerPtr (S.slots.slotPtr j)) := by
        simpa only [UInt64.add_zero] using hW 0 (by decide)
      simp [hW0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
    have hOff1 (a : UInt64) (aN : Nat) (hA : a.toNat = aN) (h : aN ≤ 632) :
        (buf + a).toNat = buf.toNat + aN := by
      rw [u64_add_toNat_noWrap (by omega), hA]
    have hOff2 (a b : UInt64) (aN bN : Nat) (hA : a.toNat = aN) (hB : b.toNat = bN) (h : aN + bN ≤ 632) :
        (buf + a + b).toNat = buf.toNat + aN + bN := by
      have h1 := hOff1 a aN hA (by omega)
      rw [u64_add_toNat_noWrap (by omega), h1, hB]
    have hJ0 := hForJ 2 (by decide) (buf + 152) (by
      rw [hOff1 152 152 rfl (by decide)]
      omega) (by
      rw [hOff1 152 152 rfl (by decide)]
      omega)
    have hJOf (j : Nat) (hj : j < 10) (o : UInt64) (oN : Nat) (ho : o.toNat = oN) (hle : 152 + oN + 56 ≤ 632) :=
      hForJ j hj (buf + 152 + o) (by
        rw [hOff2 152 o 152 oN rfl ho (by omega)]
        omega) (by
        rw [hOff2 152 o 152 oN rfl ho (by omega)]
        omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem7
    rcases hMem7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hJ0
    · exact hJOf 3 (by decide) 56 56 rfl (by decide)
    · exact hJOf 4 (by decide) 112 112 rfl (by decide)
    · exact hJOf 5 (by decide) 168 168 rfl (by decide)
    · exact hJOf 6 (by decide) 224 224 rfl (by decide)
    · exact hJOf 7 (by decide) 280 280 rfl (by decide)
    · exact hJOf 8 (by decide) 336 336 rfl (by decide)
  have hInfoOrigLen (info : CpiAccountInfo) (hIn : info ∈ cpiActiveInfos sBuf.mem inv) :
      memReadU64 sBuf.mem (info.infoPtr + 16) = info.dataLen ∧
      info.dataLen = memReadU64 sBuf.mem (info.lamportsPtr + 8) ∧
      info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    have hMem7 : info ∈ [i0, i1, i2, i3, i4, i5, i6] := hInvInfos ▸ mem_infos_of_mem_active hIn
    have hLenOk (j : Nat) (hj : j < 10) :
        s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
          memReadU64 sBuf.mem (S.slots.slotPtr j + ABI.accLamportsOffset + 8) ∧
        s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
      have hLo := hSlotLo j hj
      have hHi := hSlotHi j hj
      have hL72 : (S.slots.slotPtr j + ABI.accLamportsOffset).toNat = (S.slots.slotPtr j).toNat + 72 :=
        u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
      have hL80 : (S.slots.slotPtr j + ABI.accDataLenOffset).toNat = (S.slots.slotPtr j).toNat + 80 :=
        u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
      have hPtrEq : S.slots.slotPtr j + ABI.accLamportsOffset + 8 = S.slots.slotPtr j + ABI.accDataLenOffset := by
        apply UInt64.toNat_inj.mp
        rw [u64_add_toNat_noWrap (b := 8) (by omega), hL72, h8, hL80]
      have hEq1 : s.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => hAbove x (by
          unfold inSpan at hx
          omega)
      have hEq2 : memReadU64 sBuf.mem (S.slots.slotPtr j + ABI.accDataLenOffset) =
          S.slots.sPre.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (s1 := sBuf) (by omega) fun x hx => hAboveBuf x (by
          unfold inSpan at hx
          omega)
      have hBnd : (S.slots.acct ⟨j, by omega⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat := hMaxLen j hj
      have hDl := (S.facts j (by omega)).dataLen
      refine ⟨by rw [hPtrEq, hEq1, hEq2], ?_⟩
      rw [hEq1, hDl]
      apply UInt64.le_iff_toNat_le.mpr
      have hLt := Nat.lt_of_le_of_lt hBnd (by decide : MAX_ACCOUNT_DATA_LEN.toNat < 2 ^ 64)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt]
      exact hBnd
    have hInfoLenEq : memReadU64 sBuf.mem (info.infoPtr + 16) = info.dataLen := by
      have hDec : info ∈ decodeCpiInfos sBuf.mem (buf + 152) 7 := by
        rw [hDecInfos, hInvInfos]
        exact hMem7
      simp only [decodeCpiInfos, List.mem_cons, List.not_mem_nil, or_false] at hDec
      rcases hDec with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem7
    rcases hMem7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hInfoLenEq, hLenOk 2 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 3 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 4 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 5 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 6 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 7 (by decide)⟩
    · exact ⟨hInfoLenEq, hLenOk 8 (by decide)⟩
  exact ⟨hInfoMemEq, hInfoOrigLen⟩

private theorem cpi_credit_sys_step {c : Chain} {rewPid percProg cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {qv0 : ChainAcct} {avail : UInt64} {s sBuf : SvmState}
    {buf : Ptr} {inv : CpiInvocation} {propMem : UInt64 → UInt8}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg)
      [] startEpochIx rewPid)
    (hLkQv : c.accts qVault = some qv0) (hQvSz : qv0.data.size = 165)
    (hMaxLen : ∀ j (hj : j < 10),
      (S.slots.acct ⟨j, by
        rw [show (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
          splTokenProgId percProg).length = 10 from rfl]
        exact hj⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hBufPos : 0 < buf.toNat) (hBufHi : buf.toNat + 632 ≤ STACK_MEM_HI.toNat)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x)
    (hAboveBuf : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sBuf.mem x = S.slots.sPre.mem x)
    (hPropCall : sBuf.cpiHandler sBuf.mem inv = (0, propMem))
    (hPropOut : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x → propMem x = sBuf.mem x)
    (hPropRd : memReadU64 propMem (dataPtr (S.slots.slotPtr 7) + 64) =
      memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr 7) + 64) + avail)
    (hBufLinked : sBuf.linkedCalleeProgs = [pubkeyToBytes percProg])
    (hBufBase : sBuf.cpiBaselineMem = none) (hBufAlloc : sBuf.txDataAllocated = 0)
    (hInvDef : inv = decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
      sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges
      sBuf.slot sBuf.epochStartTimestamp sBuf.epoch sBuf.leaderScheduleEpoch
      sBuf.unixTimestamp sBuf.rent sBuf.callerSlotOrigDataLens)
    (hInvProg : inv.progKeyPtr = keyPtr (S.slots.slotPtr 9))
    (hDecInfos : decodeCpiInfos sBuf.mem (buf + 152) 7 = inv.infos)
    (hInvInfos : inv.infos =
      [mkCreditInfo s (buf + 152) (S.slots.slotPtr 2),
       mkCreditInfo s (buf + 152 + 56) (S.slots.slotPtr 3),
       mkCreditInfo s (buf + 152 + 112) (S.slots.slotPtr 4),
       mkCreditInfo s (buf + 152 + 168) (S.slots.slotPtr 5),
       mkCreditInfo s (buf + 152 + 224) (S.slots.slotPtr 6),
       mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7),
       mkCreditInfo s (buf + 152 + 336) (S.slots.slotPtr 8)])
    (hPrivValid : cpiPrivilegesValid sBuf.mem inv = true)
    (hInfosValid : cpiAccountInfosValid sBuf.mem inv = true)
    (hAct5 : mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7) ∈ cpiActiveInfos sBuf.mem inv)
    (hWr5 : cpiMetaAllowsWrite sBuf.mem inv
      (mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7)) = true) :
    ∃ sCpi,
      sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 56) 1 sBuf = .ok 0 sCpi ∧
      sCpi.stackSp = sBuf.stackSp ∧ sCpi.slot = sBuf.slot ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        sCpi.mem x = S.slots.sPre.mem x) ∧
      sCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) + avail := by
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId percProg).length = 10 := rfl
  have hStLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat :=
    (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  let i5 := mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7)
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by omega⟩)
  dsimp only at hI7
  rw [hA7, hQvSz] at hI7
  have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  obtain ⟨hInfoMemEq, hInfoOrigLen⟩ :=
    cpi_credit_info_props S hLkQv hQvSz hMaxLen hBufPos hBufHi hAbove hAboveBuf hPropOut hDecInfos hInvInfos
  have hIncZero : cpiTotalDataIncrease sBuf.mem propMem inv (cpiActiveInfos sBuf.mem inv) = 0 := by
    have hGo : ∀ l, (∀ info ∈ l, info ∈ cpiActiveInfos sBuf.mem inv) →
        cpiTotalDataIncrease sBuf.mem propMem inv l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons info rest ih =>
        unfold cpiTotalDataIncrease
        have hIn := hl info (List.mem_cons_self ..)
        have hM := (hInfoMemEq info hIn).2.1
        have hL := (hInfoOrigLen info hIn).1
        rw [hM, hL, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        simp
    exact hGo _ (fun _ h => h)
  have hLensValid : cpiDataLensValid sBuf.mem propMem inv (cpiActiveInfos sBuf.mem inv) = true := by
    unfold cpiDataLensValid
    apply List.all_eq_true.mpr
    intro info hIn
    have hM := hInfoMemEq info hIn
    have hL := hInfoOrigLen info hIn
    split
    · rfl
    · simp only [hM.2.1, hM.2.2.1, hL.1, hL.2.1.symm, beq_self_eq_true, Bool.true_and,
        Bool.and_eq_true, decide_eq_true_eq, hL.2.2, Nat.le_add_right, and_self]
  have hWb : cpiCommittedWritebackOk sBuf.mem propMem inv = true := by
    unfold cpiCommittedWritebackOk
    have hSumEq : cpiLamportsSumDedup sBuf.mem propMem inv sBuf.mem (cpiActiveInfos sBuf.mem inv) =
        cpiLamportsSumDedup sBuf.mem propMem inv propMem (cpiActiveInfos sBuf.mem inv) := by
      have hGo : ∀ l, (∀ info ∈ l, info ∈ cpiActiveInfos sBuf.mem inv) →
          cpiLamportsSumDedup sBuf.mem propMem inv sBuf.mem l =
            cpiLamportsSumDedup sBuf.mem propMem inv propMem l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons info rest ih =>
          unfold cpiLamportsSumDedup
          have hIn := hl info (List.mem_cons_self ..)
          have hLam := (hInfoMemEq info hIn).1
          rw [hLam, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      exact hGo _ (fun _ h => h)
    dsimp only
    rw [hSumEq, beq_self_eq_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro info hIn
    simp [(hInfoMemEq info hIn).2.2.2]
  have hMode : cpiModeOf sBuf inv = .committed := by
    simp only [cpiModeOf, hBufLinked]
    have hK9 : readPubkey sBuf (keyPtr (S.slots.slotPtr 9)) = percProg := by
      have hLo := hSlotLo 9 (by decide)
      have hHi := hSlotHi 9 (by decide)
      have hKLo : (keyPtr (S.slots.slotPtr 9)).toNat = (S.slots.slotPtr 9).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hAboveBuf x (by omega)).trans (S.facts 9 (by omega)).key
    have hMB : memReadBytes sBuf.mem inv.progKeyPtr 32 = pubkeyToBytes percProg := by
      rw [hInvProg, memReadBytes_32_eq_pubkeyToBytes sBuf (keyPtr (S.slots.slotPtr 9)), hK9]
    simp [hMB]
  have hSys := sysInvokeSignedC_succeeds buf (buf + 152) 7 (buf + 560 + 56) 1 sBuf inv propMem
    (by
      intro h0
      rw [h0] at hBufPos
      exact Nat.lt_irrefl 0 hBufPos)
    (Or.inr (by
      intro h0
      have h152 : (buf + 152).toNat = buf.toNat + 152 := u64_add_ofNat_toNat_noWrap (k := 152) (by omega)
      rw [h0] at h152
      have hZ : (0 : UInt64).toNat = 0 := rfl
      omega))
    (by decide) hInvDef hPrivValid hInfosValid (by simp [hBufBase])
    hPropCall (fun _ => hWb) hLensValid
    (by
      rw [hIncZero, UInt64.add_zero]
      exact UInt64.le_refl _)
    (by
      rw [hBufAlloc, hIncZero]
      decide)
  refine ⟨_, hSys, rfl, rfl, ?_, ?_⟩
  · intro x hx hNot
    dsimp only
    rw [hPropOut x hNot]
    split
    · exact hAboveBuf x hx
    · exact hAboveBuf x hx
  · have hWin5 : ∃ w ∈ (cpiActiveInfos sBuf.mem inv).filterMap
        (cpiWriteWindowOf sBuf.mem propMem inv · (cpiModeOf sBuf inv)),
        ∀ x, inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x → w.contains x = true := by
      have hLen5 : i5.dataLen = 165 := by
        have hL := (hInfoOrigLen i5 hAct5).2.1
        have hLo := hSlotLo 7 (by decide)
        have hHi := hSlotHi 7 (by decide)
        have hL72 : (S.slots.slotPtr 7 + ABI.accLamportsOffset).toNat = (S.slots.slotPtr 7).toNat + 72 :=
          u64_add_ofNat_toNat_noWrap (k := 72) (by omega)
        have hL80 : (S.slots.slotPtr 7 + ABI.accDataLenOffset).toNat = (S.slots.slotPtr 7).toNat + 80 :=
          u64_add_ofNat_toNat_noWrap (k := 80) (by omega)
        have hPtrEq : S.slots.slotPtr 7 + ABI.accLamportsOffset + 8 = S.slots.slotPtr 7 + ABI.accDataLenOffset := by
          apply UInt64.toNat_inj.mp
          rw [u64_add_toNat_noWrap (b := 8) (by omega), hL72, h8, hL80]
        have hEq2 : memReadU64 sBuf.mem (S.slots.slotPtr 7 + ABI.accDataLenOffset) =
            S.slots.sPre.readU64 (S.slots.slotPtr 7 + ABI.accDataLenOffset) :=
          readU64_eq_of_memEqRange (s1 := sBuf) (by omega) fun x hx => hAboveBuf x (by
            unfold inSpan at hx
            omega)
        rw [hL, show i5.lamportsPtr = S.slots.slotPtr 7 + ABI.accLamportsOffset from rfl,
          hPtrEq, hEq2, (S.facts 7 (by omega)).dataLen, hA7, hQvSz]
        rfl
      have hNewLen5 : memReadU64 propMem (i5.infoPtr + 16) = 165 := by
        rw [(hInfoMemEq i5 hAct5).2.1, (hInfoOrigLen i5 hAct5).1, hLen5]
      let w5 : CpiWriteWindow :=
        { lamportsPtr := i5.lamportsPtr, lamportsAllowed := true,
          ownerPtr := i5.ownerPtr, infoPtr := i5.infoPtr,
          dataPtr := i5.dataPtr, maxLen := 165, isOwned := true }
      refine ⟨w5, ?_, ?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨i5, hAct5, ?_⟩
        unfold cpiWriteWindowOf
        have hWb165 : cpiWritebackDataLen 165 165 = 165 := by decide
        simp [hMode, hNewLen5, hLen5, hWb165, w5]
        exact ⟨hWr5, Or.inl (Or.inl rfl), (fun h => by cases h), Or.inr rfl⟩
      · intro x hx
        unfold inSpan at hx
        unfold CpiWriteWindow.contains
        have hLe : dataPtr (S.slots.slotPtr 7) ≤ x := UInt64.le_iff_toNat_le.mpr (by omega)
        simp only [w5, i5, mkCreditInfo, Bool.or_eq_true, Bool.true_and]
        refine Or.inr (Or.inr (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr ?_)))
        have hSub := u64_sub_toNat_noWrap hLe
        have h165 : (165 : UInt64).toNat = 165 := rfl
        omega
    obtain ⟨w, hwIn, hwCov⟩ := hWin5
    let newMem : UInt64 → UInt8 := fun a =>
      if ((cpiActiveInfos sBuf.mem inv).filterMap
          (cpiWriteWindowOf sBuf.mem propMem inv · (cpiModeOf sBuf inv))).any (·.contains a)
      then propMem a else sBuf.mem a
    have hNewEq : ∀ x, inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        newMem x = propMem x := fun x hx => by
      dsimp only [newMem]
      have hAny : ((cpiActiveInfos sBuf.mem inv).filterMap
          (cpiWriteWindowOf sBuf.mem propMem inv · (cpiModeOf sBuf inv))).any (·.contains x) = true :=
        List.any_eq_true.mpr ⟨w, hwIn, hwCov x hx⟩
      rw [hAny]
      rfl
    have hPre7 : memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) :=
      readU64_eq_of_memEqRange (s1 := sBuf) (by omega) fun x hx => hAboveBuf x (by
        unfold inSpan at hx
        omega)
    have hRdPost : memReadU64 newMem (dataPtr (S.slots.slotPtr 7) + 64) =
        memReadU64 propMem (dataPtr (S.slots.slotPtr 7) + 64) :=
      readU64_eq_of_memEqRange (s1 := { sBuf with mem := newMem }) (s2 := { sBuf with mem := propMem })
        (by omega) hNewEq
    change memReadU64 newMem (dataPtr (S.slots.slotPtr 7) + 64) = _
    rw [hRdPost, hPropRd, hPre7]

theorem cpi_credit_fwd {c : Chain} {rewPid percProg cfgKey epKey dex mkt rewAuth qMint
    dexVault qVault : Pubkey} {dex0 mkt0 dv0 qv0 : ChainAcct} {bump : UInt8} {avail : UInt64}
    {accs7Ptr : Ptr} {s : SvmState}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId percProg)
      [] startEpochIx rewPid)
    (hLkDex : c.accts dex = some dex0) (hLkMkt : c.accts mkt = some mkt0)
    (hLkDv : c.accts dexVault = some dv0) (hLkQv : c.accts qVault = some qv0)
    (hDexEx : dex0.executable = false) (hMktEx : mkt0.executable = false)
    (hDvEx : dv0.executable = false) (hQvEx : qv0.executable = false)
    (hQvSz : qv0.data.size = 165)
    (hMaxLen : ∀ j (hj : j < 10),
      (S.slots.acct ⟨j, by
        rw [show (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
          splTokenProgId percProg).length = 10 from rfl]
        exact hj⟩).data.size ≤ MAX_ACCOUNT_DATA_LEN.toNat)
    (hPda : RewPdaReady cfgKey rewAuth rewPid bump)
    (hA0 : s.readU64 accs7Ptr = S.slots.slotPtr 2)
    (hA1 : s.readU64 (accs7Ptr + 8) = S.slots.slotPtr 3)
    (hA2 : s.readU64 (accs7Ptr + 16) = S.slots.slotPtr 4)
    (hA3 : s.readU64 (accs7Ptr + 24) = S.slots.slotPtr 5)
    (hA4 : s.readU64 (accs7Ptr + 32) = S.slots.slotPtr 6)
    (hA5 : s.readU64 (accs7Ptr + 40) = S.slots.slotPtr 7)
    (hA6 : s.readU64 (accs7Ptr + 48) = S.slots.slotPtr 8)
    (hRoom : StackRoom s 633)
    (hAbove : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = S.slots.sPre.mem x)
    (hCpiH : s.cpiHandler = fundedCreditCpi avail)
    (hLinked : s.linkedCalleeProgs = [pubkeyToBytes percProg])
    (hBaseNone : s.cpiBaselineMem = none)
    (hTxAlloc : s.txDataAllocated = 0)
    (hCaller : s.callerProgramId = pubkeyToBytes rewPid)
    (hPriv : s.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrigLens : s.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hSlot : s.slot = c.slot) :
    ∃ sCpi,
      cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0)) bump s =
        .ok () sCpi ∧
      sCpi.stackSp = s.stackSp - 632 ∧ sCpi.slot = c.slot ∧
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        sCpi.mem x = S.slots.sPre.mem x) ∧
      sCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) + avail := by
  have hSlotLo (j : Nat) (hj : j < 10) : ACC_MEM_LO.toNat ≤ (S.slots.slotPtr j).toNat :=
    (S.slots.slot_info (S.nonDup ⟨j, hj⟩)).1
  have hSlotHi (j : Nat) (hj : j < 10) : (S.slots.slotPtr j).toNat + 88 < 2 ^ 64 := by
    have hI := S.slots.slot_info (S.nonDup ⟨j, hj⟩)
    dsimp only at hI
    omega
  have h632 : (632 : UInt64).toNat = 632 := rfl
  have hBufN : (s.stackSp - 632).toNat = s.stackSp.toNat - 632 := u64_sub_toNat_noWrap (by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega)
  have hBufPos : 0 < (s.stackSp - 632).toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    omega
  have hBufHi : (s.stackSp - 632).toNat + 632 ≤ STACK_MEM_HI.toNat := by
    have h1 : 633 ≤ s.stackSp.toNat := hRoom.1
    have h2 : s.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
    omega
  obtain ⟨sBuf, hRun, hPl, hSpBuf, hOutBuf, hI0, hI1, hI2, hI3, hI4, _, _,
    hM0, hM1, hM2, hM3, hM4, hM5, hM6, hDecInfos, hTag, hBump,
    hSe0, hSe1, hSe2, hSe3, hSe4, hSe5, hSg0, hSg1⟩ :=
    cpiClaimReward_build_prefix (percProg := S.slots.slotPtr 9) (cfg := S.slots.slotPtr 0)
      (claimAmt := avail) (bump := bump)
      hA0 hA1 hA2 hA3 hA4 hA5 hA6
      ⟨hSlotLo 2 (by decide), hSlotLo 3 (by decide), hSlotLo 4 (by decide), hSlotLo 5 (by decide),
       hSlotLo 6 (by decide), hSlotLo 7 (by decide), hSlotLo 8 (by decide)⟩
      ⟨hSlotHi 2 (by decide), hSlotHi 3 (by decide), hSlotHi 4 (by decide), hSlotHi 5 (by decide),
       hSlotHi 6 (by decide), hSlotHi 7 (by decide), hSlotHi 8 (by decide)⟩
      hRoom
  obtain ⟨buf, hBufEq⟩ : ∃ b, b = s.stackSp - 632 := ⟨s.stackSp - 632, rfl⟩
  rw [← hBufEq] at hBufN hBufPos hBufHi hRun hSpBuf hOutBuf hI0 hI1 hI2 hI3 hI4
  rw [← hBufEq] at hM0 hM1 hM2 hM3 hM4 hM5 hM6 hDecInfos hTag hBump
  rw [← hBufEq] at hSe0 hSe1 hSe2 hSe3 hSe4 hSe5 hSg0 hSg1 ⊢
  have hAboveBuf : ∀ x, STACK_MEM_HI.toNat ≤ x.toNat → sBuf.mem x = S.slots.sPre.mem x := fun x hx =>
    (hOutBuf x (by
      unfold inSpanNat
      omega)).trans (hAbove x hx)
  obtain ⟨_, _, hPlEq⟩ := hPl
  have hBufCpi : sBuf.cpiHandler = fundedCreditCpi avail := hPlEq ▸ hCpiH
  have hBufLinked : sBuf.linkedCalleeProgs = [pubkeyToBytes percProg] := hPlEq ▸ hLinked
  have hBufBase : sBuf.cpiBaselineMem = none := hPlEq ▸ hBaseNone
  have hBufAlloc : sBuf.txDataAllocated = 0 := hPlEq ▸ hTxAlloc
  have hBufCaller : sBuf.callerProgramId = pubkeyToBytes rewPid := hPlEq ▸ hCaller
  have hBufPriv : sBuf.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges := hPlEq ▸ hPriv
  have hBufOrigLens : sBuf.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens :=
    hPlEq ▸ hOrigLens
  have hBufSlot : sBuf.slot = c.slot := hPlEq ▸ hSlot
  let inv := decodeCpiInvocation sBuf.mem buf (buf + 152) 7 (buf + 560 + 56) 1
      sBuf.callerProgramId sBuf.txDataAllocated sBuf.callerSlotPrivileges
      sBuf.slot sBuf.epochStartTimestamp sBuf.epoch sBuf.leaderScheduleEpoch
      sBuf.unixTimestamp sBuf.rent sBuf.callerSlotOrigDataLens
  have hInvProg : inv.progKeyPtr = keyPtr (S.slots.slotPtr 9) := hI0
  have hInvMp : inv.metasPtr = buf + 40 := hI1
  have hInvMl : inv.metasLen = 7 := hI2
  have hInvSP : inv.seedsPtr = buf + 560 + 56 := rfl
  have hInvSL : inv.seedsLen = 1 := rfl
  have hInvCal : inv.callerProgramId = sBuf.callerProgramId := rfl
  have hInvPr : inv.callerSlotPrivileges = sBuf.callerSlotPrivileges := rfl
  have hInvCS : inv.callerSlots = decodeCpiCallerSlots sBuf.mem sBuf.callerSlotOrigDataLens := rfl
  have hInvInfos : inv.infos =
      [mkCreditInfo s (buf + 152) (S.slots.slotPtr 2),
       mkCreditInfo s (buf + 152 + 56) (S.slots.slotPtr 3),
       mkCreditInfo s (buf + 152 + 112) (S.slots.slotPtr 4),
       mkCreditInfo s (buf + 152 + 168) (S.slots.slotPtr 5),
       mkCreditInfo s (buf + 152 + 224) (S.slots.slotPtr 6),
       mkCreditInfo s (buf + 152 + 280) (S.slots.slotPtr 7),
       mkCreditInfo s (buf + 152 + 336) (S.slots.slotPtr 8)] := by
    show decodeCpiInfos sBuf.mem (buf + 152) (7 : UInt64).toNat = _
    exact hDecInfos
  have hDecEq : decodeCpiInfos sBuf.mem (buf + 152) 7 = inv.infos := hDecInfos.trans hInvInfos.symm
  obtain ⟨hPrivValid, hInfosValid, _, _, _, _, ⟨hAct5, hWr5⟩, _⟩ :=
    cpiClaimReward_guards S hLkDex hLkMkt hLkDv hLkQv hDexEx hMktEx hDvEx hQvEx hPda
      hBufPos hBufHi hAboveBuf hBufCaller hBufPriv hBufOrigLens
      hInvMp hInvMl hInvSP hInvSL hInvCal hInvPr hInvCS hInvInfos
      hM0 hM1 hM2 hM3 hM4 hM5 hM6
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      hTag hBump hSe0 hSe1 hSe2 hSe3 hSe4 hSe5 hSg0 hSg1
  have hA7 : S.slots.acct ⟨7, by simp [startEpochMetas]⟩ = qv0 := AgaveAuto.acctOrEmpty_eq_of_lookup hLkQv
  have hI7 := S.slots.slot_info (S.nonDup ⟨7, by simp [startEpochMetas]⟩)
  dsimp only at hI7
  rw [hA7, hQvSz] at hI7
  have hD7 : (dataPtr (S.slots.slotPtr 7)).toNat = (S.slots.slotPtr 7).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD7_64 : (dataPtr (S.slots.slotPtr 7) + 64).toNat = (dataPtr (S.slots.slotPtr 7)).toNat + 64 :=
    u64_add_ofNat_toNat_noWrap (k := 64) (by omega)
  obtain ⟨propMem, hPropDef⟩ : ∃ pm, pm = memWriteU64 sBuf.mem (dataPtr (S.slots.slotPtr 7) + 64)
      (memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr 7) + 64) + avail) := ⟨_, rfl⟩
  have hPropCall : sBuf.cpiHandler sBuf.mem inv = (0, propMem) := by
    rw [hBufCpi, hPropDef]
    unfold fundedCreditCpi
    rw [hInvInfos]
    rfl
  have hPropOut : ∀ x, ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x → propMem x = sBuf.mem x := by
    intro x hx
    rw [hPropDef, memWriteU64_eq_writeU64_fun sBuf]
    exact mem_writeU64_outside_span sBuf _ x _ (by omega) hx
  have hPropRd : memReadU64 propMem (dataPtr (S.slots.slotPtr 7) + 64) =
      memReadU64 sBuf.mem (dataPtr (S.slots.slotPtr 7) + 64) + avail := by
    rw [hPropDef, memWriteU64_eq_writeU64_fun sBuf]
    exact SvmState.readU64_writeU64_same sBuf _ _
  obtain ⟨sCpi, hSys, hSpCpi, hSlCpi, hFrCpi, hRdCpi⟩ :=
    cpi_credit_sys_step S hLkQv hQvSz hMaxLen hBufPos hBufHi hAbove hAboveBuf hPropCall
      hPropOut hPropRd hBufLinked hBufBase hBufAlloc rfl hInvProg hDecEq hInvInfos
      hPrivValid hInfosValid hAct5 hWr5
  have hCall : cpiClaimReward (S.slots.slotPtr 9) accs7Ptr avail (keyPtr (S.slots.slotPtr 0)) bump s =
      .ok () sCpi := by
    rw [hRun (fun st => (sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 56) 1 >>=
      fun rc => SolanaM.require (rc == 0) rc) st) rfl]
    exact (bind_ok hSys (f := fun rc => SolanaM.require (rc == 0) rc)).trans
      (require_succeeds _ _ _ rfl)
  have hSpFinal : sCpi.stackSp = buf := hSpCpi.trans hSpBuf
  have hSlFinal : sCpi.slot = c.slot := hSlCpi.trans hBufSlot
  exact ⟨sCpi, hCall, hSpFinal, hSlFinal, hFrCpi, hRdCpi⟩

end Percolator.Reward.Proofs
