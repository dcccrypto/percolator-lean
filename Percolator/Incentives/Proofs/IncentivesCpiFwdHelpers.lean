import Percolator.Incentives.Proofs.IncentivesClaim
import LeanSVM.Verify.CryptoPda

/-!
# Percolator.Incentives.Proofs.IncentivesCpiFwdHelpers

Shared constructive CPI forward helpers for `IncentivesOp3NV` (SPL `MintTo`) and
`IncentivesOp5NV` (System `Allocate` / `Assign`):
- `getClockSlot_cfg` and `claimPrefix_cfg` (`CpiStaging.CfgKept` + scalar fields),
- `pda3_signedBySeeds` (3-seed PDA signer bridge via `CryptoPda`),
- `stage_mint_full` (full `CpiStaging.stageWord` + `Pda3BufAt` + `CfgKept` for `SignedMint`),
- `validInput_of_hdr_kept` and `callerSlotConsistent_of_hdr_kept` (header-preserving `ValidSerializedInput`),
- `slot_inSlotFull_lt_afterAccs` (disjointness of account slots from `afterAccsPtr`).
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs Percolator.Verify.AbstractIncentivesSpecs

theorem getClockSlot_cfg {s t : SvmState} {sl : UInt64}
    (h : getClockSlot s = .ok sl t) :
    CfgKept s t ∧ t.callerProgramId = s.callerProgramId ∧
    t.txDataAllocated = s.txDataAllocated ∧ t.slot = s.slot ∧
    t.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ t.cpiTrace = s.cpiTrace := by
  unfold getClockSlot at h
  obtain ⟨buf, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rc, s2, h3, h4⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨_, s3, h5, h6⟩ := (bind_ok_iff ..).mp h4
  have hs1 : CfgKept s s1 ∧ s1.callerProgramId = s.callerProgramId ∧
      s1.txDataAllocated = s.txDataAllocated ∧ s1.slot = s.slot ∧
      s1.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ s1.cpiTrace = s.cpiTrace := by
    unfold stackAlloc rawStackAlloc at h1
    cases h1
    exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hs2 : CfgKept s1 s2 ∧ s2.callerProgramId = s1.callerProgramId ∧
      s2.txDataAllocated = s1.txDataAllocated ∧ s2.slot = s1.slot ∧
      s2.callerSlotOrigDataLens = s1.callerSlotOrigDataLens ∧ s2.cpiTrace = s1.cpiTrace := by
    unfold getClock sysGetClock at h3
    split at h3
    · cases h3
      exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
    · split at h3
      · cases h3
      · cases h3
        exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hs3 : s3 = s2 := by
    unfold SolanaM.require at h5
    split at h5
    · cases h5
      rfl
    · cases h5
  have hs4 : t = s3 := by
    unfold rawLoadU64 at h6
    cases h6
    rfl
  subst hs4
  subst hs3
  exact ⟨hs2.1.trans hs1.1, hs2.2.1.trans hs1.2.1, hs2.2.2.1.trans hs1.2.2.1,
    hs2.2.2.2.1.trans hs1.2.2.2.1, hs2.2.2.2.2.1.trans hs1.2.2.2.2.1,
    hs2.2.2.2.2.2.trans hs1.2.2.2.2.2⟩

theorem claimPrefix_cfg {input : Ptr} {s mid : SvmState}
    {res : AccountView × AccountView × AccountView × AccountView × UInt64 × Ptr × UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : claimPrefix input s = .ok res mid) :
    CfgKept s mid ∧ mid.callerProgramId = s.callerProgramId ∧
    mid.txDataAllocated = s.txDataAllocated ∧ mid.slot = s.slot ∧
    mid.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ mid.cpiTrace = s.cpiTrace := by
  unfold claimPrefix claimOpenSlot checkRec checkTokenProg at h
  simp only [bind_assoc] at h
  svm_symexec h
  have hClk := getClockSlot_cfg hgetClockSlot
  have hMd : s₂ = s₁ := ((Math.mulDiv64_ok_iff ..).mp hmulDiv).2.2
  rw [hs₄, hs₃, hMd]
  exact hClk

theorem pda3_decode_seedGroup {u : SvmState} {sbuf keySeedPtr : Ptr}
    {tag : UInt32} {bump : UInt8}
    (hPos : 0 < sbuf.toNat) (hNW : sbuf.toNat + 72 < 2 ^ 64) (hSeedNe : keySeedPtr ≠ 0)
    (hBuf : SplTokenSpecs.Pda3BufAt u sbuf tag keySeedPtr bump) :
    sbuf + 56 ≠ 0 ∧
    decodeSignerSeedGroup u.mem (memReadU64 u.mem (sbuf + 56))
      (memReadU64 u.mem (sbuf + 56 + 8)).toNat =
      some (pda3SeedsBytes tag (readPubkey u keySeedPtr) bump) := by
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have h0 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at h0
    change _ = 0 at h0
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    change sbuf.toNat = 0 at h0
    omega
  have hS0' : memReadU64 u.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 u.mem (sbuf + 56 + 8) = 3 := by
    rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]
    exact hSL
  have hA0' : memReadU64 u.mem (sbuf + 8) = sbuf := hA0
  have hL0' : memReadU64 u.mem (sbuf + 8 + 8) = 4 := by
    rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
    exact hL0
  have hA1' : memReadU64 u.mem (sbuf + 8 + 16) = keySeedPtr := by
    rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
    exact hA1
  have hL1' : memReadU64 u.mem (sbuf + 8 + 16 + 8) = 32 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]
    exact hL1
  have hA2' : memReadU64 u.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]
    exact hA2
  have hL2' : memReadU64 u.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc,
      show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]
    exact hL2
  have hDec0 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16 + 16 + 16) 0 = some [] := rfl
  have hDec1 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16 + 16) 1 =
      some (memReadBytes u.mem (sbuf + 4) 1) := by
    unfold decodeSignerSeedGroup
    dsimp only
    rw [hA2', hL2', hDec0]
    simp only [show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((1 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 4 (by decide)),
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
  have hDec2 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16) 2 =
      some (memReadBytes u.mem keySeedPtr 32 ++ memReadBytes u.mem (sbuf + 4) 1) := by
    unfold decodeSignerSeedGroup
    dsimp only
    rw [hA1', hL1', hDec1]
    simp only [show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((32 : UInt64) != 0) = true by decide, beq_false_of_ne hSeedNe,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (32 : UInt64).toNat = 32 from rfl]
  refine ⟨hNe 56 (by decide), ?_⟩
  rw [hS0', hSL', show (3 : UInt64).toNat = 3 from rfl]
  have hD : decodeSignerSeedGroup u.mem (sbuf + 8) 3 =
      some (memReadBytes u.mem sbuf 4 ++
        (memReadBytes u.mem keySeedPtr 32 ++ memReadBytes u.mem (sbuf + 4) 1)) := by
    unfold decodeSignerSeedGroup
    dsimp only
    rw [hA0', hL0', hDec2]
    simp only [show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((4 : UInt64) != 0) = true by decide, beq_false_of_ne hSbufNe,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (4 : UInt64).toNat = 4 from rfl]
  rw [hD, memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes,
    show memReadU32 u.mem sbuf = u.readU32 sbuf from rfl, hTag]
  simp only [memReadBytes, hBump]
  unfold pda3SeedsBytes
  simp only [List.append_assoc]

theorem pda3_signedBySeeds {u : SvmState} {sbuf keySeedPtr keyPtr : Ptr}
    {tag : UInt32} {bump : UInt8}
    (hPos : 0 < sbuf.toNat) (hNW : sbuf.toNat + 72 < 2 ^ 64) (hSeedNe : keySeedPtr ≠ 0)
    (hProgLen : u.callerProgramId.length = 32)
    (hBuf : SplTokenSpecs.Pda3BufAt u sbuf tag keySeedPtr bump)
    (hDer : pdaDerive (pda3SeedsBytes tag (readPubkey u keySeedPtr) bump) u.callerProgramId =
      pubkeyToBytes (readPubkey u keyPtr))
    (hOff : ConcreteIsOffCurvePda (readPubkey u keyPtr)) :
    cpiSignedBySeeds u.mem u.callerProgramId keyPtr (sbuf + 56) 1 = true := by
  rcases hBuf with ⟨hTag, hBump, hA0, hL0, hA1, hL1, hA2, hL2, hS0, hSL⟩
  have hNe : ∀ c : UInt64, c.toNat ≤ 64 → sbuf + c ≠ 0 := fun c hc h => by
    have h0 := congrArg UInt64.toNat h
    rw [u64_add_toNat_noWrap (by omega)] at h0
    change _ = 0 at h0
    omega
  have hSbufNe : sbuf ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    change sbuf.toNat = 0 at h0
    omega
  have hS0' : memReadU64 u.mem (sbuf + 56) = sbuf + 8 := hS0
  have hSL' : memReadU64 u.mem (sbuf + 56 + 8) = 3 := by
    rw [u64_add_assoc, show (56 : UInt64) + 8 = 64 from rfl]
    exact hSL
  have hA0' : memReadU64 u.mem (sbuf + 8) = sbuf := hA0
  have hL0' : memReadU64 u.mem (sbuf + 8 + 8) = 4 := by
    rw [u64_add_assoc, show (8 : UInt64) + 8 = 16 from rfl]
    exact hL0
  have hA1' : memReadU64 u.mem (sbuf + 8 + 16) = keySeedPtr := by
    rw [u64_add_assoc, show (8 : UInt64) + 16 = 24 from rfl]
    exact hA1
  have hL1' : memReadU64 u.mem (sbuf + 8 + 16 + 8) = 32 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 8) = 32 from rfl]
    exact hL1
  have hA2' : memReadU64 u.mem (sbuf + 8 + 16 + 16) = sbuf + 4 := by
    rw [u64_add_assoc, u64_add_assoc, show (8 : UInt64) + (16 + 16) = 40 from rfl]
    exact hA2
  have hL2' : memReadU64 u.mem (sbuf + 8 + 16 + 16 + 8) = 1 := by
    rw [u64_add_assoc, u64_add_assoc, u64_add_assoc,
      show (8 : UInt64) + (16 + (16 + 8)) = 48 from rfl]
    exact hL2
  have hDec0 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16 + 16 + 16) 0 = some [] := rfl
  have hDec1 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16 + 16) 1 =
      some (memReadBytes u.mem (sbuf + 4) 1) := by
    unfold decodeSignerSeedGroup
    dsimp only
    rw [hA2', hL2', hDec0]
    simp only [show decide ((1 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((1 : UInt64) != 0) = true by decide, beq_false_of_ne (hNe 4 (by decide)),
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (1 : UInt64).toNat = 1 from rfl, List.append_nil]
  have hDec2 : decodeSignerSeedGroup u.mem (sbuf + 8 + 16) 2 =
      some (memReadBytes u.mem keySeedPtr 32 ++ memReadBytes u.mem (sbuf + 4) 1) := by
    unfold decodeSignerSeedGroup
    dsimp only
    rw [hA1', hL1', hDec1]
    simp only [show decide ((32 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
      show ((32 : UInt64) != 0) = true by decide, beq_false_of_ne hSeedNe,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show (32 : UInt64).toNat = 32 from rfl]
  have hDec : decodeSignerSeedGroup u.mem (sbuf + 8) 3 =
      some (pda3SeedsBytes tag (readPubkey u keySeedPtr) bump) := by
    have hD : decodeSignerSeedGroup u.mem (sbuf + 8) 3 =
        some (memReadBytes u.mem sbuf 4 ++
          (memReadBytes u.mem keySeedPtr 32 ++ memReadBytes u.mem (sbuf + 4) 1)) := by
      unfold decodeSignerSeedGroup
      dsimp only
      rw [hA0', hL0', hDec2]
      simp only [show decide ((4 : UInt64) > MAX_PDA_SEED_LEN) = false by decide,
        show ((4 : UInt64) != 0) = true by decide, beq_false_of_ne hSbufNe,
        Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
        show (4 : UInt64).toNat = 4 from rfl]
    rw [hD, memReadBytes_4_eq_u32ToLeBytes, memReadBytes_32_eq_pubkeyToBytes,
      show memReadU32 u.mem sbuf = u.readU32 sbuf from rfl, hTag]
    simp only [memReadBytes, hBump]
    unfold pda3SeedsBytes
    simp only [List.append_assoc]
  have hOff' : Ed25519.isOffCurveBytes (pdaDerive (pda3SeedsBytes tag (readPubkey u keySeedPtr) bump)
      u.callerProgramId) = true := by
    rw [hDer]
    exact (concreteIsOffCurvePda_iff_isOffCurveBytes _).mp hOff
  refine cpiSignedBySeeds_of_decoded (hNe 56 (by decide)) (by decide)
    (fun _ => hNe 8 (by decide)) hProgLen hS0' hSL' hDec ?_ hOff'
  rw [memReadBytes_32_eq_pubkeyToBytes]
  exact hDer

private def mintIssue (q : SignedMint.Request) (b : Ptr) (m d a : AccountView) : SolanaM Unit := do
  let buf ← stackAlloc 272
  let metas := buf + 40
  let infos := buf + 88
  let data := buf + 256
  storeU8 data 0 7
  storeU64 data 1 q.amount
  writeMeta metas m 1 0
  writeMeta (metas + 16) d 1 0
  writeMeta (metas + 32) a 0 1
  writeAccountInfo infos m
  writeAccountInfo (infos + 56) d
  writeAccountInfo (infos + 112) a
  writeInstruction buf q.token.keyPtr metas 3 data 9
  SignedMint.invoke ⟨buf, infos, 3, b + 80, 1⟩

theorem stage_mint_full (q : SignedMint.Request) (s : SvmState) (room : StackRoom s 369)
    (mem : ∀ a ∈ SignedMint.views q, WireAuto.CpiBufAuto.inAccMem a 88) :
    let b := s.stackSp - 96
    let L := SignedMint.layout q b
    ∃ u, CpiInvokeSpec (SignedMint.prepared q s b) u L.call q.token ⟨b - 272 + 256, 9⟩ L.entries L.views ∧
      CpiScratchFrame (b - 272) b (SignedMint.prepared q s b) u ∧
      CfgKept s u ∧
      u.txDataAllocated = s.txDataAllocated ∧
      u.slot = s.slot ∧
      u.callerProgramId = s.callerProgramId ∧
      SplTokenSpecs.Pda3BufAt u (b + 24) q.tag q.seed q.bump ∧
      cpiMetaFlagsValid u.mem L.metasPtr L.entries.length = true ∧
      (L.call.inv u).metasPtr = b - 272 + 40 ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [7] ++ u64ToLeBytes q.amount ∧
      SignedMint.run q s = SignedMint.invoke L.call u := by
  intro b L
  have lo := room.1
  have hi := room.2
  have base : b.toNat = s.stackSp.toNat - 96 :=
    u64_sub_toNat_noWrap (show 96 ≤ s.stackSp.toNat by omega)
  have bound := s.stackSp.toNat_lt
  have fit : b.toNat + 96 ≤ 2 ^ 64 := by omega
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have hBase24 : (b + 24).toNat = b.toNat + 24 := u64_add_toNat_noWrap (by omega)
  let t0 := ((({ s with stackSp := b }.writeU64 (b + 0) q.mint).writeU64 (b + 8) q.dest).writeU64
    (b + 16) q.auth)
  have hPdaOk : writePdaSigner3 (b + 24) q.tag q.seed q.bump t0 =
      .ok (b + 24 + 56) (SignedMint.prepared q s b) := rfl
  obtain ⟨_, sp, _, hCP, hTx, hSl, hPdaBuf, hFrPda, hCfgP⟩ :=
    CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _ (by omega) hPdaOk
  have spB : (SignedMint.prepared q s b).stackSp = b := sp
  have rest : StackRoom (SignedMint.prepared q s b) 272 := by
    rw [StackRoom, spB]
    exact ⟨by omega, by omega⟩
  have nz : 272 < (SignedMint.prepared q s b).stackSp := by
    rw [spB]
    exact UInt64.lt_iff_toNat_lt.mpr (show 272 < b.toNat by omega)
  obtain ⟨alloc, bg, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 272) rfl rest nz
    (congrArg (· - 272) spB)
  have layoutFit : L.Fits (b - 272) (SignedMint.prepared q s b).stackSp :=
    bg.fits_metasFirst (entries := SignedMint.entries q) (views := SignedMint.views q)
      (groups := b + 80) (count := 1)
      (by decide : 40 + 16 * 3 + 56 * 3 ≤ (272 : UInt64).toNat)
      (by decide : 3 ≤ 255) (by decide : 3 ≤ 255)
  obtain ⟨_, _, _, u, data, metas, infos, hdr, wire, sc, cfgU, _, _, ixHdr, payload, _, hFlags⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 88) (kd := 256) q.token 7 q.amount bg
      layoutFit mem rfl rfl rfl (by decide)
      (by decide : 40 + 16 * 3 ≤ 256) (by decide : 88 + 56 * 3 ≤ 256) (by decide)
  have hSize : (7 :: u64ToLeBytes q.amount : List UInt8).length = 9 := by simp [u64ToLeBytes]
  have hFlagsOk : cpiMetaFlagsValid u.mem L.metasPtr L.entries.length = true :=
    hFlags (fun e he => by
      simp only [L, SignedMint.layout, metasFirstLayout, SignedMint.entries, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · dsimp only
        exact ⟨by decide, by decide⟩
      · dsimp only
        exact ⟨by decide, by decide⟩
      · dsimp only
        exact ⟨by decide, by decide⟩)
  have hPdaBufU : SplTokenSpecs.Pda3BufAt u (b + 24) q.tag q.seed q.bump :=
    SplTokenSpecs.pda3Buf_transfer (by omega) (fun x hx => by
      apply wire.above x
      rw [spB]
      unfold inSpanNat at hx
      rw [hBase24] at hx
      omega) hPdaBuf
  have hSc : CpiScratchFrame (b - 272) b (SignedMint.prepared q s b) u := by
    rw [spB] at sc
    exact sc
  have hCfgAll : CfgKept s u := cfgU.trans hCfgP
  have hRunEq : SignedMint.run q s = SignedMint.invoke L.call u := by
    have hAlloc : stackAlloc 96 s = .ok b { s with stackSp := b } := rfl
    have hKeep (off : Ptr) (hoff : off.toNat ≤ 16) :
        (SignedMint.prepared q s b).readU64 (b + off) = t0.readU64 (b + off) := by
      have hOff : (b + off).toNat = b.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
      refine readU64_eq_of_memEqRange (by omega) fun x hx => hFrPda x ?_
      unfold inSpan at hx
      unfold inSpanNat
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega
    have hBound (off : Ptr) (hoff : off.toNat ≤ 16) : b.toNat + off.toNat + 8 ≤ 2 ^ 64 := by omega
    have hM : (SignedMint.prepared q s b).readU64 (b + 0) = q.mint := by
      rw [hKeep 0 (by decide)]
      dsimp only [t0]
      rw [readU64_writeU64_field_disj _ b 0 16 _ (by decide) (hBound _ (by decide)) (hBound _ (by decide)),
        readU64_writeU64_field_disj _ b 0 8 _ (by decide) (hBound _ (by decide)) (hBound _ (by decide))]
      simp
    have hD : (SignedMint.prepared q s b).readU64 (b + 8) = q.dest := by
      rw [hKeep 8 (by decide)]
      dsimp only [t0]
      rw [readU64_writeU64_field_disj _ b 8 16 _ (by decide) (hBound _ (by decide)) (hBound _ (by decide))]
      simp
    have hA : (SignedMint.prepared q s b).readU64 (b + 16) = q.auth := by
      rw [hKeep 16 (by decide)]
      dsimp only [t0]
      simp
    have hStep1 : SignedMint.run q s = mintIssue q b q.mint q.dest q.auth (SignedMint.prepared q s b) := by
      unfold SignedMint.run tokenMintToSigned
      rw [show ∀ k : Ptr → SolanaM Unit, (stackAlloc 96 >>= k) s = k b { s with stackSp := b }
        from fun k => by simp only [Bind.bind, SolanaM.bind, hAlloc]]
      have hStores (k : SolanaM Unit) :
          (do
            storeU64 b 0 q.mint
            storeU64 b 8 q.dest
            storeU64 b 16 q.auth
            let _ ← writePdaSigner3 (b + 24) q.tag q.seed q.bump
            k) { s with stackSp := b } = k (SignedMint.prepared q s b) := rfl
      unfold writePdaSigner3 at hStores
      simp only [bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd] at hStores
      simp only [u64_add_assoc, UInt64.reduceAdd]
      rw [hStores]
      let exec : SolanaM Unit := do
        let m ← loadU64 b 0
        let d ← loadU64 b 8
        let a ← loadU64 b 16
        mintIssue q b m d a
      refine Eq.trans (b := exec (SignedMint.prepared q s b)) (congrFun rfl _) ?_
      have hLoad : ∀ (off : UInt64) (f : UInt64 → SolanaM Unit) (st : SvmState),
          (loadU64 b off >>= f) st = f (st.readU64 (b + off)) st := fun _ _ _ => rfl
      unfold exec
      rw [hLoad 0, hM, hLoad 8, hD, hLoad 16, hA]
    rw [hStep1]
    have hSeq : ∀ {m : SolanaM Unit} {f : Unit → SolanaM Unit} {s1 s2 : SvmState},
        m s1 = .ok () s2 → (m >>= f) s1 = f () s2 := fun hm => by
      simp only [Bind.bind, SolanaM.bind, hm]
    unfold mintIssue
    simp only [L, SignedMint.layout, metasFirstLayout, SignedMint.entries, SignedMint.views,
      List.length_cons, List.length_nil, writeMetasList, writeInfosList, Nat.reduceAdd,
      Nat.reduceMul, show UInt64.ofNat 88 = 88 from rfl, u64_add_assoc, UInt64.reduceAdd]
      at metas infos
    simp only [bind_ok_iff] at data metas infos
    obtain ⟨⟨⟩, _, hOp, hAmt⟩ := data
    obtain ⟨⟨⟩, _, hm1, ⟨⟩, _, hm2, ⟨⟩, _, hm3, -, rfl⟩ := metas
    obtain ⟨⟨⟩, _, hi1, ⟨⟩, _, hi2, ⟨⟩, _, hi3, -, rfl⟩ := infos
    rw [show ∀ k : Ptr → SolanaM Unit, (stackAlloc 272 >>= k) (SignedMint.prepared q s b) =
      k (b - 272) { SignedMint.prepared q s b with stackSp := b - 272 } from fun _ => by
        simp only [Bind.bind, SolanaM.bind, alloc]]
    dsimp only
    simp only [u64_add_assoc, UInt64.reduceAdd] at hOp hAmt hm1 hm2 hm3 hi1 hi2 hi3 ⊢
    change CPI.writeInstruction (b - 272) q.token.keyPtr (b - 272 + 40) 3 (b - 272 + 256) 9 _ = _ at hdr
    rw [hSeq hOp, hSeq hAmt, hSeq hm1, hSeq hm2, hSeq hm3, hSeq hi1, hSeq hi2, hSeq hi3, hSeq hdr]
    rfl
  exact ⟨u, wire, hSc, hCfgAll, sc.txAlloc.trans hTx, sc.slot.trans hSl,
    wire.caller.trans hCP, hPdaBufU, hFlagsOk, ixHdr.2.2.1,
    wire.bytes_of_ready_len payload hSize, hRunEq⟩

theorem validInput_of_hdr_kept {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    (hNum : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat + 8 →
      s.mem x = (serializeTx c ms sg ix pid).mem x)
    (hHdr : ∀ j, j < ms.length → ∀ x,
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 →
      s.mem x = (serializeTx c ms sg ix pid).mem x)
    (hIx : ∀ x, (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat ≤ x.toNat →
      x.toNat < (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat + 8 →
      s.mem x = (serializeTx c ms sg ix pid).mem x) :
    ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) := by
  have hv0 := S.bounds.valid_input pid
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨hv0.aboveAccLo, hv0.noWrap, hv0.lenLt64, ?_, ?_, ?_⟩
  · have hNW := hv0.noWrap
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hv0.numAccsEq
    unfold inSpan at hx
    exact hNum x hx.1 (by omega)
  · intro k hk
    have hkM : k < ms.length := by
      have hLen := txAccSpecs_length c ms sg
      omega
    have hSlot0 := hv0.slotsValid k hk
    have hNd := nonDup_of_local S hkM
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hkM hNd
    have h1 := hI.1
    have h2 := hI.2.1
    unfold ValidAccSlot at hSlot0 ⊢
    rw [hNd] at hSlot0 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlot0 ⊢
    have hByte (off : UInt64) (ho : off.toNat < 88) :
        s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) =
        (serializeTx c ms sg ix pid).readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) := by
      have hNW := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) (b := off) (by omega)
      exact hHdr k hkM _ (by omega) (by omega)
    have hU64 (off : UInt64) (ho : off.toNat + 8 ≤ 88) :
        s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) =
        (serializeTx c ms sg ix pid).readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) := by
      have hNW := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) (b := off) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdr k hkM x (by omega) (by omega)
    have hPK (off : UInt64) (ho : off.toNat + 32 ≤ 88) :
        readPubkey s (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) =
        readPubkey (serializeTx c ms sg ix pid) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k + off) := by
      have hNW := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) k) (b := off) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdr k hkM x (by omega) (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSlot0.2.2.2.2.2.2.2.2⟩
    · exact (hHdr k hkM _ (Nat.le_refl _) (by omega)).trans hSlot0.1
    · exact (hByte ABI.accIsSignerOffset (by decide)).trans hSlot0.2.1
    · exact (hByte ABI.accIsWritableOffset (by decide)).trans hSlot0.2.2.1
    · exact (hByte ABI.accIsExecutableOffset (by decide)).trans hSlot0.2.2.2.1
    · exact (hPK ABI.accKeyOffset (by decide)).trans hSlot0.2.2.2.2.1
    · exact (hPK ABI.accOwnerOffset (by decide)).trans hSlot0.2.2.2.2.2.1
    · exact (hU64 ABI.accLamportsOffset (by decide)).trans hSlot0.2.2.2.2.2.2.1
    · exact (hU64 ABI.accDataLenOffset (by decide)).trans hSlot0.2.2.2.2.2.2.2.1
  · have hAftEq : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
        ACC_MEM_LO.toNat + 8 + accOffsetNat (txAccSpecs c ms sg) (txAccSpecs c ms sg).length :=
      hv0.accPtr_toNat (k := (txAccSpecs c ms sg).length) (Nat.le_refl _)
    have hLe := accOffsetNat_le_total (accs := txAccSpecs c ms sg) (k := (txAccSpecs c ms sg).length) (Nat.le_refl _)
    have hNW := hv0.noWrap
    refine (readU64_eq_of_memEqRange (by omega) fun x hx => ?_).trans hv0.ixLenEq
    unfold inSpan at hx
    exact hIx x hx.1 (by omega)

theorem callerSlotConsistent_of_valid {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s : SvmState}
    (S : LocalTxSetup c ms sg ix pid)
    (hv : ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size))
    (hOrig : s.callerSlotOrigDataLens = (serializeTx c ms sg ix pid).callerSlotOrigDataLens)
    {j : Nat} (hj : j < ms.length) {mustNonExec : Bool}
    (hNE : mustNonExec = true → (c.acctOrEmpty (ms[j]'hj).key).executable = false) :
    AgaveAuto.CallerSlotConsistent s (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) mustNonExec := by
  have hjS : j < (txAccSpecs c ms sg).length := by
    have := txAccSpecs_length c ms sg
    omega
  have hLen255 : (txAccSpecs c ms sg).length ≤ 255 := by
    rw [txAccSpecs_length]
    exact S.bounds.1
  have hUniq : ∀ k (hk : k < j), ((txAccSpecs c ms sg)[k]'(by omega)).isDup = false →
      ((txAccSpecs c ms sg)[k]'(by omega)).key ≠ ((txAccSpecs c ms sg)[j]'hjS).key := by
    intro k hk hkNd
    have hkM : k < ms.length := by omega
    have hNeKey := txAccSpecs_nonDup_key_ne c ms sg hkM hj (Nat.ne_of_lt hk) hkNd (nonDup_of_local S hj)
    have hK1 := (txAccSpecs_nonDup_fields c ms sg hkM hkNd).1
    have hK2 := (txAccSpecs_nonDup_fields c ms sg hj (nonDup_of_local S hj)).1
    rw [hK1, hK2]
    exact hNeKey
  refine AgaveAuto.CallerSlotConsistent.of_validInput hv hLen255 hjS
    (nonDup_of_local S hj) hUniq ?_ ?_
  · cases mustNonExec with
    | false => rfl
    | true =>
      have hSlot := hv.slotsValid j hjS
      unfold ValidAccSlot at hSlot
      rw [nonDup_of_local S hj] at hSlot
      simp only [Bool.false_eq_true, ↓reduceIte] at hSlot
      have hSpec := txAccSpecs_nonDup_fields c ms sg hj (nonDup_of_local S hj)
      have hEx0 : ((txAccSpecs c ms sg)[j]'hjS).isExecutable = 0 := by
        rw [hSpec.2.2.2.2.2.1, hNE rfl]
        rfl
      have hMem0 : s.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accIsExecutableOffset) = 0 :=
        hSlot.2.2.2.1.trans hEx0
      simp [hMem0]
  · intro k hk hkNd
    rw [hOrig]
    have hv0 := S.bounds.valid_input pid
    change (origDataLensOfSpecs ACC_MEM_LO (txAccSpecs c ms sg)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) k)).getD _ = _
    rw [hv0.origDataLensOfSpecs_accPtr hk hkNd]
    rfl

theorem mid_hdr_eq_of_writes {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {mid : SvmState}
    (S : LocalTxSetup c ms sg ix pid) (hLen : 3 ≤ ms.length)
    (hMidWrites : WritesOnly (serializeTx c ms sg ix pid) mid
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 2), ReceiptCheckpoint.size),
       (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 1), EpochPool.size)])
    {j : Nat} (hj : j < ms.length) (x : Ptr)
    (hx1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat)
    (hx2 : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88) :
    mid.mem x = (serializeTx c ms sg ix pid).mem x := by
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
  have h1 := hI.1
  have h2 := hI.2.1
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSpS := sp_le (c := c) (ms := ms) (sg := sg) (ix := ix) (pid := pid)
  refine hMidWrites x (by omega) fun w hw hwx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  rcases hw with rfl | rfl
  · have hI2 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 2) (by omega)
      (nonDup_of_local S (j := 2) (by omega))
    have hdp2 := dataPtr_toNat_eq pid S.bounds (j := 2) (by omega)
      (nonDup_of_local S (j := 2) (by omega))
    have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
    dsimp only [inSpan] at hwx
    obtain ⟨ha, hb⟩ := hwx
    by_cases hEq : j = 2
    · subst hEq
      omega
    · have h1' := hI2.1
      have h2' := hI2.2.1
      exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds (i := 2) (by omega) hj
        (Ne.symm hEq) (nonDup_of_local S (j := 2) (by omega)) (nonDup_of_local S hj)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · have hI1 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 1) (by omega)
      (nonDup_of_local S (j := 1) (by omega))
    have hdp1 := dataPtr_toNat_eq pid S.bounds (j := 1) (by omega)
      (nonDup_of_local S (j := 1) (by omega))
    have h104 : EpochPool.size.toNat = 104 := rfl
    dsimp only [inSpan] at hwx
    obtain ⟨ha, hb⟩ := hwx
    by_cases hEq : j = 1
    · subst hEq
      omega
    · have h1' := hI1.1
      have h2' := hI1.2.1
      exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds (i := 1) (by omega) hj
        (Ne.symm hEq) (nonDup_of_local S (j := 1) (by omega)) (nonDup_of_local S hj)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

theorem decodeCpiInfos_dataLen (mem : Ptr → UInt8) :
    ∀ (n : Nat) (p : Ptr) (info : CpiAccountInfo),
      info ∈ decodeCpiInfos mem p n → memReadU64 mem (info.infoPtr + 16) = info.dataLen
  | 0, _, _, h => False.elim (List.not_mem_nil h)
  | k + 1, p, info, h => by
    simp only [decodeCpiInfos, List.mem_cons] at h
    rcases h with rfl | h'
    · rfl
    · exact decodeCpiInfos_dataLen mem k (p + 56) info h'

theorem memAllZero_of_zero (m : Ptr → UInt8) :
    ∀ (n : Nat) (p : Ptr), (∀ k, k < n → m (p + UInt64.ofNat k) = 0) →
      memAllZero m p n = true
  | 0, _, _ => rfl
  | k + 1, p, h => by
    unfold memAllZero
    have h0 : m p = 0 := by
      have := h 0 (Nat.zero_lt_succ k)
      rwa [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at this
    rw [h0]
    simp only [beq_self_eq_true, Bool.true_and]
    refine memAllZero_of_zero m k (p + 1) fun j hj => ?_
    have hA : p + 1 + UInt64.ofNat j = p + UInt64.ofNat (j + 1) := by
      rw [u64_add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_comm]
    rw [hA]
    exact h (j + 1) (Nat.succ_lt_succ hj)

theorem memAllZero_at {m : Ptr → UInt8} :
    ∀ {n : Nat} {p : Ptr}, memAllZero m p n = true →
      ∀ k, k < n → m (p + UInt64.ofNat k) = 0
  | 0, _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | n + 1, p, h, k, hk => by
    unfold memAllZero at h
    have ⟨h0, hRest⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
      exact beq_iff_eq.mp h0
    | succ j =>
      have hA : p + UInt64.ofNat (j + 1) = p + 1 + UInt64.ofNat j := by
        rw [u64_add_assoc]
        congr 1
        apply UInt64.toNat_inj.mp
        simp [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.add_comm]
      rw [hA]
      exact memAllZero_at hRest j (Nat.lt_of_succ_lt_succ hk)

theorem memZeroBytes_at (m : Ptr → UInt8) (n : Nat) (p : Ptr) (hNW : p.toNat + n < 2 ^ 64)
    {k : Nat} (hk : k < n) : memZeroBytes m p n (p + UInt64.ofNat k) = 0 := by
  unfold memZeroBytes memFillBytes
  have hSub : p + UInt64.ofNat k - p = UInt64.ofNat k := by
    apply UInt64.toNat_inj.mp
    have hK : (UInt64.ofNat k).toNat = k := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hAdd : (p + UInt64.ofNat k).toNat = p.toNat + k := by
      rw [u64_add_toNat_noWrap (by omega), hK]
    rw [u64_sub_toNat_noWrap (by omega), hAdd, hK]
    omega
  rw [hSub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [hk]

theorem memCopyBytes_outside (m : Ptr → UInt8) (n : Nat) (dst src x : Ptr)
    (hNW : dst.toNat + n < 2 ^ 64) (hOut : ¬ inSpanNat dst n x) :
    memCopyBytes m dst src n x = m x := by
  unfold memCopyBytes
  have hGe : ¬ (x - dst).toNat < n := by
    by_cases hLe : dst.toNat ≤ x.toNat
    · rw [u64_sub_toNat_noWrap hLe]
      intro hLt
      exact hOut ⟨hLe, by omega⟩
    · have hWrap : (x - dst).toNat = 2 ^ 64 - dst.toNat + x.toNat := by
        rw [UInt64.toNat_sub]
        have hx := x.toNat_lt
        have hd := dst.toNat_lt
        exact Nat.mod_eq_of_lt (by omega)
      omega
  simp [hGe]

theorem memReadBytes_eq_of_span {m1 m2 : Ptr → UInt8} (p : Ptr) :
    ∀ (n : Nat), p.toNat + n < 2 ^ 64 →
      (∀ x, inSpanNat p n x → m1 x = m2 x) →
      memReadBytes m1 p n = memReadBytes m2 p n
  | 0, _, _ => rfl
  | k + 1, hNW, hEq => by
    unfold memReadBytes
    have h1Off : (1 : UInt64).toNat = 1 := rfl
    have h0 : m1 p = m2 p := hEq p ⟨Nat.le_refl _, by omega⟩
    have h1 : (p + 1).toNat = p.toNat + 1 := by
      rw [u64_add_toNat_noWrap (by omega), h1Off]
    rw [h0, memReadBytes_eq_of_span (p + 1) k (by omega) fun x hx => by
      unfold inSpanNat at hx
      exact hEq x ⟨by omega, by omega⟩]

theorem memWriteU64_at_k (m : Ptr → UInt8) (p v : UInt64) (hNW : p.toNat + 8 ≤ 2 ^ 64)
    {k : Nat} (hk : k < 8) :
    memWriteU64 m p v (p + UInt64.ofNat k) = (v >>> UInt64.ofNat (8 * k)).toUInt8 := by
  have hDiff (a b : UInt64) (ha : a.toNat < 8) (hb : b.toNat < 8) (hne : a ≠ b) :
      (p + a == p + b) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro hEq
    have hN := congrArg UInt64.toNat hEq
    rw [u64_add_toNat_noWrap (by omega), u64_add_toNat_noWrap (by omega)] at hN
    exact hne (UInt64.toNat_inj.mp (by omega))
  have h01 : (p == p + 1) = false := by
    have h := hDiff 0 1 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h02 : (p == p + 2) = false := by
    have h := hDiff 0 2 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h03 : (p == p + 3) = false := by
    have h := hDiff 0 3 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h04 : (p == p + 4) = false := by
    have h := hDiff 0 4 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h05 : (p == p + 5) = false := by
    have h := hDiff 0 5 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h06 : (p == p + 6) = false := by
    have h := hDiff 0 6 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  have h07 : (p == p + 7) = false := by
    have h := hDiff 0 7 (by decide) (by decide) (by decide)
    rwa [u64_add_0] at h
  unfold memWriteU64 memWriteU8
  match k, hk with
  | 0, _ =>
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    simp only [h01, h02, h03, h04, h05, h06, h07, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hZ : v >>> (0 : UInt64) = v := UInt64.toNat_inj.mp (by simp)
    change v.toUInt8 = (v >>> 0).toUInt8
    rw [hZ]
  | 1, _ =>
    have h17 := hDiff 1 7 (by decide) (by decide) (by decide)
    have h16 := hDiff 1 6 (by decide) (by decide) (by decide)
    have h15 := hDiff 1 5 (by decide) (by decide) (by decide)
    have h14 := hDiff 1 4 (by decide) (by decide) (by decide)
    have h13 := hDiff 1 3 (by decide) (by decide) (by decide)
    have h12 := hDiff 1 2 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 1 = 1 from rfl, h17, h16, h15, h14, h13, h12,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 2, _ =>
    have h27 := hDiff 2 7 (by decide) (by decide) (by decide)
    have h26 := hDiff 2 6 (by decide) (by decide) (by decide)
    have h25 := hDiff 2 5 (by decide) (by decide) (by decide)
    have h24 := hDiff 2 4 (by decide) (by decide) (by decide)
    have h23 := hDiff 2 3 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 2 = 2 from rfl, h27, h26, h25, h24, h23,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 3, _ =>
    have h37 := hDiff 3 7 (by decide) (by decide) (by decide)
    have h36 := hDiff 3 6 (by decide) (by decide) (by decide)
    have h35 := hDiff 3 5 (by decide) (by decide) (by decide)
    have h34 := hDiff 3 4 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 3 = 3 from rfl, h37, h36, h35, h34,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 4, _ =>
    have h47 := hDiff 4 7 (by decide) (by decide) (by decide)
    have h46 := hDiff 4 6 (by decide) (by decide) (by decide)
    have h45 := hDiff 4 5 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 4 = 4 from rfl, h47, h46, h45,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 5, _ =>
    have h57 := hDiff 5 7 (by decide) (by decide) (by decide)
    have h56 := hDiff 5 6 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 5 = 5 from rfl, h57, h56,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 6, _ =>
    have h67 := hDiff 6 7 (by decide) (by decide) (by decide)
    simp only [show UInt64.ofNat 6 = 6 from rfl, h67,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  | 7, _ =>
    simp only [show UInt64.ofNat 7 = 7 from rfl, beq_self_eq_true, ↓reduceIte]
    rfl

theorem memReadU64_eq_zero_byte (m : Ptr → UInt8) (p : Ptr) (hZ : memReadU64 m p = 0)
    {k : Nat} (hk : k < 8) : m (p + UInt64.ofNat k) = 0 := by
  have hOrZ64 : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have hN : a.toNat ||| b.toNat = 0 := by
      have := congrArg UInt64.toNat h
      simpa [UInt64.toNat_or] using this
    have ha : a.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (fun x => x.testBit i) hN
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      exact hi.1.trans (Nat.zero_testBit i).symm
    have hb : b.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (fun x => x.testBit i) hN
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      exact hi.2.trans (Nat.zero_testBit i).symm
    exact ⟨UInt64.toNat_inj.mp ha, UInt64.toNat_inj.mp hb⟩
  have hOrZ32 : ∀ a b : UInt32, (a ||| b) = 0 → a = 0 ∧ b = 0 := by
    intro a b h
    have hN : a.toNat ||| b.toNat = 0 := by
      have := congrArg UInt32.toNat h
      simpa [UInt32.toNat_or] using this
    have ha : a.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (fun x => x.testBit i) hN
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      exact hi.1.trans (Nat.zero_testBit i).symm
    have hb : b.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := congrArg (fun x => x.testBit i) hN
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      exact hi.2.trans (Nat.zero_testBit i).symm
    exact ⟨UInt32.toNat_inj.mp ha, UInt32.toNat_inj.mp hb⟩
  have hShZ32 : ∀ (b : UInt8) (sh : UInt32), sh.toNat ≤ 24 → (b.toUInt32 <<< sh) = 0 → b = 0 := by
    intro b sh hSh h
    have hN := congrArg UInt32.toNat h
    rw [UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32] at hN
    have hMod : sh.toNat % 32 = sh.toNat := Nat.mod_eq_of_lt (by omega)
    rw [hMod, Nat.shiftLeft_eq] at hN
    have hPow : 2 ^ sh.toNat ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) hSh
    have hLt : b.toNat * 2 ^ sh.toNat < 2 ^ 32 := by
      have hb := b.toNat_lt
      have h32 : 256 * 2 ^ 24 = 2 ^ 32 := by decide
      calc b.toNat * 2 ^ sh.toNat ≤ b.toNat * 2 ^ 24 := Nat.mul_le_mul_left _ hPow
        _ < 256 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right hb (by decide)
        _ = 2 ^ 32 := h32
    rw [Nat.mod_eq_of_lt hLt] at hN
    have hPos : 0 < 2 ^ sh.toNat := Nat.pow_pos (by decide)
    exact UInt8.toNat_inj.mp ((Nat.mul_eq_zero.mp hN).resolve_right (Nat.ne_of_gt hPos))
  have hU32Zero : ∀ (q : Ptr), memReadU32 m q = 0 →
      m q = 0 ∧ m (q + 1) = 0 ∧ m (q + 2) = 0 ∧ m (q + 3) = 0 := by
    intro q hq
    unfold memReadU32 at hq
    obtain ⟨h02, h3⟩ := hOrZ32 _ _ hq
    obtain ⟨h01, h2⟩ := hOrZ32 _ _ h02
    obtain ⟨h0, h1⟩ := hOrZ32 _ _ h01
    exact ⟨UInt8.toNat_inj.mp (by simpa [UInt8.toNat_toUInt32] using congrArg UInt32.toNat h0),
      hShZ32 _ 8 (by decide) h1, hShZ32 _ 16 (by decide) h2, hShZ32 _ 24 (by decide) h3⟩
  unfold memReadU64 at hZ
  obtain ⟨hLo, hHi⟩ := hOrZ64 _ _ hZ
  have hLo32 : memReadU32 m p = 0 :=
    UInt32.toNat_inj.mp (by simpa [UInt32.toNat_toUInt64] using congrArg UInt64.toNat hLo)
  have hHi32 : memReadU32 m (p + 4) = 0 := by
    have hN := congrArg UInt64.toNat hHi
    rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64] at hN
    have hMod : (32 : UInt64).toNat % 64 = 32 := by decide
    rw [hMod, Nat.shiftLeft_eq] at hN
    have hLt : (memReadU32 m (p + 4)).toNat * 2 ^ 32 < 2 ^ 64 := by
      have hb := (memReadU32 m (p + 4)).toNat_lt
      have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      calc (memReadU32 m (p + 4)).toNat * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
            Nat.mul_lt_mul_of_pos_right hb (by decide)
        _ = 2 ^ 64 := h64
    rw [Nat.mod_eq_of_lt hLt] at hN
    exact UInt32.toNat_inj.mp ((Nat.mul_eq_zero.mp hN).resolve_right (by decide))
  have ⟨a0, a1, a2, a3⟩ := hU32Zero p hLo32
  have ⟨b0, b1, b2, b3⟩ := hU32Zero (p + 4) hHi32
  match k, hk with
  | 0, _ =>
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0]
    exact a0
  | 1, _ => exact a1
  | 2, _ => exact a2
  | 3, _ => exact a3
  | 4, _ => exact b0
  | 5, _ =>
    rw [show UInt64.ofNat 5 = 4 + 1 from rfl, ← u64_add_assoc]
    exact b1
  | 6, _ =>
    rw [show UInt64.ofNat 6 = 4 + 2 from rfl, ← u64_add_assoc]
    exact b2
  | 7, _ =>
    rw [show UInt64.ofNat 7 = 4 + 3 from rfl, ← u64_add_assoc]
    exact b3

theorem checkSystemProg_succeeds {s : SvmState} {sysProg : AccountView}
    (hOwn : readPubkey s (AccountView.keyPtr sysProg) = systemProgId) :
    CPI.checkSystemProg sysProg s = .ok () s := by
  unfold CPI.checkSystemProg
  simp only [bind_ok_iff, loadU64, rawLoadU64_ok_iff, require_ok_iff]
  unfold readPubkey systemProgId Pubkey.zero at hOwn
  have hZ := Pubkey.mk.inj hOwn
  refine ⟨_, s, ⟨rfl, rfl⟩, _, s, ⟨rfl, rfl⟩, _, s, ⟨rfl, rfl⟩, _, s, ⟨rfl, rfl⟩, ?_, rfl⟩
  rw [u64_add_0, hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2]
  rfl

theorem writeMetasList_singleton (p : Ptr) (a : AccountView) (w sg : UInt8) :
    writeMetasList p [(a, w, sg)] = CPI.writeMeta p a w sg := by
  funext s
  unfold writeMetasList
  simp only [Bind.bind, SolanaM.bind]
  cases CPI.writeMeta p a w sg s with
  | ok _ _ => rfl
  | err _ _ => rfl

theorem writeInfosList_singleton (p : Ptr) (a : AccountView) :
    writeInfosList p [a] = CPI.writeAccountInfo p a := by
  funext s
  unfold writeInfosList
  simp only [Bind.bind, SolanaM.bind]
  cases CPI.writeAccountInfo p a s with
  | ok _ _ => rfl
  | err _ _ => rfl

theorem sysAlloc_handler_succeeds {mem : Ptr → UInt8} {inv : CpiInvocation}
    {acc : CpiAccountInfo} {rest : List CpiAccountInfo} {space : UInt64}
    (hSys : memReadPubkey mem inv.progKeyPtr = systemProgId)
    (hLen : inv.dataLen ≥ 12) (hOp : memReadU32 mem inv.dataPtr = 8)
    (hRes : resolveDefaultCpiInfos mem inv = some (acc :: rest))
    (hSpace : memReadU64 mem (inv.dataPtr + 4) = space)
    (hSig : cpiCalleeIsSigner mem inv 0 acc = true)
    (hWrt : cpiCalleeIsWritable mem inv 0 acc = true)
    (hDL0 : acc.dataLen = 0) (hOwn0 : memIsZero32 mem acc.ownerPtr = true)
    (hSpLe : space ≤ MAX_PERMITTED_DATA_INCREASE)
    (hNoWrap : inv.txDataAllocated ≤ inv.txDataAllocated + space)
    (hBud : inv.txDataAllocated + space ≤ MAX_TX_DATA_ALLOC) :
    defaultCpiHandler mem inv = (0, memZeroBytes
      (memWriteU64 (memWriteU64 mem (acc.infoPtr + 16) space) (acc.lamportsPtr + 8) space)
      acc.dataPtr space.toNat) := by
  unfold memReadPubkey systemProgId Pubkey.zero at hSys
  have hW := Pubkey.mk.inj hSys
  have hL4 : ¬ inv.dataLen < 4 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) hLen)
  have hL12 : ¬ inv.dataLen < 12 := UInt64.not_lt.mpr hLen
  have hN2 : ((8 : UInt32) == 2) = false := by decide
  have hSpGt : ¬ space > MAX_PERMITTED_DATA_INCREASE := UInt64.not_lt.mpr hSpLe
  have hNW : ¬ inv.txDataAllocated + space < inv.txDataAllocated := UInt64.not_lt.mpr hNoWrap
  have hB : ¬ inv.txDataAllocated + space > MAX_TX_DATA_ALLOC := UInt64.not_lt.mpr hBud
  unfold defaultCpiHandler
  simp only [hRes, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hL4, hL12, hOp, hN2, hSpace, hSig, hWrt,
    hDL0, hOwn0, hSpGt, hNW, hB, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    bne_self_eq_false, beq_self_eq_true, decide_false, ↓reduceIte]
  rfl

theorem sysAssign_handler_succeeds {mem : Ptr → UInt8} {inv : CpiInvocation}
    {acc : CpiAccountInfo} {rest : List CpiAccountInfo}
    (hSys : memReadPubkey mem inv.progKeyPtr = systemProgId)
    (hLen : inv.dataLen ≥ 36) (hOp : memReadU32 mem inv.dataPtr = 1)
    (hRes : resolveDefaultCpiInfos mem inv = some (acc :: rest))
    (hSig : cpiCalleeIsSigner mem inv 0 acc = true)
    (hWrt : cpiCalleeIsWritable mem inv 0 acc = true)
    (hOwn0 : memIsZero32 mem acc.ownerPtr = true)
    (hZero : memAllZero mem acc.dataPtr acc.dataLen.toNat = true)
    (hOwnAcc : STACK_MEM_HI.toNat ≤ acc.ownerPtr.toNat)
    (hOwnNW : acc.ownerPtr.toNat + 32 < 2 ^ 64) :
    ∃ prop, defaultCpiHandler mem inv = (0, prop) ∧
      (∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = mem x) ∧
      (∀ x, ¬ inSpanNat acc.ownerPtr 32 x → prop x = mem x) := by
  unfold memReadPubkey systemProgId Pubkey.zero at hSys
  have hW := Pubkey.mk.inj hSys
  have hL4 : ¬ inv.dataLen < 4 := UInt64.not_lt.mpr (UInt64.le_trans (by decide) hLen)
  have hL36 : ¬ inv.dataLen < 36 := UInt64.not_lt.mpr hLen
  have hN2 : ((1 : UInt32) == 2) = false := by decide
  have hN8 : ((1 : UInt32) == 8) = false := by decide
  unfold defaultCpiHandler
  simp only [hRes, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2, hL4, hL36, hOp, hN2, hN8, hSig, hWrt,
    hOwn0, hZero, Bool.not_true, Bool.or_self, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
  by_cases hEq : memEq32 mem acc.ownerPtr (inv.dataPtr + 4) = true
  · simp only [hEq, ↓reduceIte]
    exact ⟨mem, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · simp only [hEq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨memCopyBytes mem acc.ownerPtr (inv.dataPtr + 4) 32, rfl, fun x hx => ?_, fun x hx => ?_⟩
    · exact memCopyBytes_outside mem 32 acc.ownerPtr (inv.dataPtr + 4) x hOwnNW fun hIn => by
        unfold inSpanNat at hIn
        omega
    · exact memCopyBytes_outside mem 32 acc.ownerPtr (inv.dataPtr + 4) x hOwnNW hx

end Percolator.Incentives.Proofs
