import Percolator.Verify.AbstractRewardOpenWitnessStartPre

/-!
Forward dispatch step for `RewardModule.dispatch` Op 1 (`handleStartEpoch`) given concrete
executions of `accs7` staging, `cpiClaimReward`, and `startEpochTail`.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessStartDisp

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.AbstractRewardOpenWitnessStartPre

private theorem ok_u64 {s : SvmState} {p off v : UInt64} (h : s.readU64 (p + off) = v) :
    loadU64 p off s = .ok v s := by
  change SvmStep.ok (s.readU64 (p + off)) s = .ok v s
  rw [h]

private theorem ok_u32 {s : SvmState} {p off : UInt64} {v : UInt32} (h : s.readU32 (p + off) = v) :
    loadU32 p off s = .ok v s := by
  change SvmStep.ok (s.readU32 (p + off)) s = .ok v s
  rw [h]

private theorem ok_u8 {s : SvmState} {p off : UInt64} {v : UInt8} (h : s.mem (p + off) = v) :
    loadU8 p off s = .ok v s := by
  change SvmStep.ok (s.mem (p + off)) s = .ok v s
  rw [h]

private theorem ok_len {s : SvmState} {a : AccountView} {v : UInt64}
    (h : s.readU64 (a + ABI.accDataLenOffset) = v) :
    AccountView.dataLen a s = .ok v s := by
  change SvmStep.ok (s.readU64 (a + ABI.accDataLenOffset)) s = .ok v s
  rw [h]

private theorem ok_req {s : SvmState} {b : Bool} {e : UInt64} (h : b = true) :
    SolanaM.require b e s = .ok () s := by
  unfold SolanaM.require
  rw [h]
  rfl

theorem startEpoch_disp_of_seq {s sMid t sPost : SvmState}
    {cfg ep dex mkt auth mint vault qVault tok prog : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (H : StartLinkedPre s cfg ep dex mkt auth mint vault qVault tok prog ix progId)
    (hA7 : (do
        let accs7 ← stackAlloc 56
        storeU64 accs7 0 dex
        storeU64 accs7 8 mkt
        storeU64 accs7 16 auth
        storeU64 accs7 24 mint
        storeU64 accs7 32 vault
        storeU64 accs7 40 qVault
        storeU64 accs7 48 tok
        pure accs7) s = .ok (STACK_MEM_HI - 56) sMid)
    (hBumpM : sMid.mem (cfg.dataPtr + RewOff.pdaBump) = 0)
    (hCpiRun : cpiClaimReward prog (STACK_MEM_HI - 56) 500 cfg.keyPtr 0 sMid = .ok () t)
    (hDst' : t.readU64 (qVault.dataPtr + 64) = 510)
    (hTail : startEpochTail cfg ep false 500 t = .ok () sPost) :
    RewardModule.dispatch ACC_MEM_LO s = .ok () sPost := by
  have hND (a : AccountView) (ha : a ∈ [cfg, ep, dex, mkt, auth, mint, vault, qVault, tok, prog]) :
      AccountView.requireNonDup a PErr.aliasedAccounts s = .ok () s := by
    unfold AccountView.requireNonDup
    rw [bind_ok_iff]
    refine ⟨ABI.nonDupMarker, s, ?_, rfl⟩
    change SvmStep.ok (s.mem a) s = .ok ABI.nonDupMarker s
    rw [H.ndAll a ha]
  have hWr (a : AccountView) (hw : s.mem (a + ABI.accIsWritableOffset) ≠ 0) :
      (AccountView.isWritable a >>= fun b => SolanaM.require b Err.invalidAccountData) s = .ok () s := by
    rw [bind_ok_iff]
    refine ⟨true, s, ?_, rfl⟩
    unfold AccountView.isWritable
    rw [bind_ok_iff]
    refine ⟨s.mem (a + ABI.accIsWritableOffset), s, rfl, ?_⟩
    simp [bne_iff_ne, hw]
  have hPkEq (p q : Ptr) (he : readPubkey s p = readPubkey s q) : pubkeyEq p q s = .ok true s :=
    (fwd_pubkeyEq_true p q s he).1
  have hTok : LeanSVM.Token2022.checkTokenOr2022ProgWithErr tok PErr.invalidTokenProg s = .ok () s :=
    (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff tok PErr.invalidTokenProg s s).mpr
      ⟨rfl, Or.inl H.claimPre.tokKey⟩
  have hReqK (p q : Ptr) (e : UInt64) (he : readPubkey s p = readPubkey s q) : requireKeyEq p q e s = .ok () s := by
    unfold requireKeyEq
    rw [bind_ok_iff]
    exact ⟨true, s, hPkEq p q he, rfl⟩
  have hA7' : (stackAlloc 56 >>= fun accs7 => storeU64 accs7 0 dex >>= fun _ =>
      storeU64 accs7 8 mkt >>= fun _ => storeU64 accs7 16 auth >>= fun _ =>
      storeU64 accs7 24 mint >>= fun _ => storeU64 accs7 32 vault >>= fun _ =>
      storeU64 accs7 40 qVault >>= fun _ => storeU64 accs7 48 tok >>= fun _ =>
      pure accs7) s = .ok (STACK_MEM_HI - 56) sMid := hA7
  obtain ⟨a7, s1, hAl, hSts⟩ := (bind_ok_iff ..).mp hA7'
  obtain ⟨_, s2, h1, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s3, h2, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s4, h3, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s5, h4, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s6, h5, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s7, h6, hSts⟩ := (bind_ok_iff ..).mp hSts
  obtain ⟨_, s8, h7, hPure⟩ := (bind_ok_iff ..).mp hSts
  cases hPure
  unfold RewardModule.dispatch
  rw [bind_ok_iff]
  refine ⟨(10, cfg, ix, progId), s, H.parse, ?_⟩
  rw [bind_ok_iff]
  refine ⟨(), s, by
    rw [H.ixLen]
    rfl, ?_⟩
  rw [bind_ok_iff]
  refine ⟨1, s, ok_u8 H.ixOp, ?_⟩
  unfold handleStartEpoch checkRewardCfg Percolator.RewardModule.requireNonDup
  simp only [bind_assoc]
  refine (bind_ok_iff ..).mpr ⟨(10, cfg, ix, progId), s, H.parse,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨ep, s, H.c1,
    (bind_ok_iff ..).mpr ⟨dex, s, H.c2,
    (bind_ok_iff ..).mpr ⟨mkt, s, H.c3,
    (bind_ok_iff ..).mpr ⟨auth, s, H.c4,
    (bind_ok_iff ..).mpr ⟨mint, s, H.c5,
    (bind_ok_iff ..).mpr ⟨vault, s, H.c6,
    (bind_ok_iff ..).mpr ⟨qVault, s, H.c7,
    (bind_ok_iff ..).mpr ⟨tok, s, H.c8,
    (bind_ok_iff ..).mpr ⟨prog, s, H.c9,
    (bind_ok_iff ..).mpr ⟨(), s, hND cfg (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND ep (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND dex (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND mkt (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND auth (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND mint (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND vault (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND qVault (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND tok (by simp),
    (bind_ok_iff ..).mpr ⟨(), s, hND prog (by simp), ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [← bind_assoc, bind_ok_iff]
  refine ⟨(), s, hWr cfg H.wCfg, ?_⟩
  rw [← bind_assoc, bind_ok_iff]
  refine ⟨(), s, hWr ep H.wEp, ?_⟩
  refine (bind_ok_iff ..).mpr ⟨true, s, hPkEq cfg.ownerPtr progId H.cfgOwn,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨RewOff.size, s, ok_len H.cfgLen,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨MAGIC_REWARD, s, ok_u32 H.cfgMagic,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq ep.ownerPtr progId H.epOwn,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨EpochOff.size, s, ok_len H.epLen,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨0, s, ok_u32 H.epMagic0,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨s.readU64 (ep + ABI.accLamportsOffset), s, rfl,
    (bind_ok_iff ..).mpr ⟨(), s, ok_req (bne_iff_ne.mpr H.epFunded),
    (bind_ok_iff ..).mpr ⟨0, s, ok_u64 H.cfgAct0,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq prog.keyPtr (cfg.dataPtr + RewOff.percProg) H.cfgProg,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq dex.keyPtr (cfg.dataPtr + RewOff.dex) H.cfgDex,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq mkt.keyPtr (cfg.dataPtr + RewOff.market) H.cfgMkt,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq mint.keyPtr (cfg.dataPtr + RewOff.quoteMint) H.cfgMint,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨true, s, hPkEq qVault.keyPtr (cfg.dataPtr + RewOff.quoteVault) H.cfgQV,
    (bind_ok_iff ..).mpr ⟨(), s, rfl,
    (bind_ok_iff ..).mpr ⟨(), s, hTok,
    (bind_ok_iff ..).mpr ⟨(), s,
      hReqK mint.ownerPtr tok.keyPtr PErr.invalidTokenProg (H.claimPre.mintOwn.trans H.claimPre.tokKey.symm),
    (bind_ok_iff ..).mpr ⟨(), s,
      hReqK qVault.ownerPtr tok.keyPtr PErr.invalidTokenProg
        (H.claimPre.destOwn.trans H.claimPre.tokKey.symm),
      ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [bind_ok_iff]
  refine ⟨true, s, hPkEq mkt.ownerPtr prog.keyPtr H.claimPre.mktOwn, ?_⟩
  rw [bind_ok_iff]
  refine ⟨MktOff.size, s, ok_len H.claimPre.mktLen, ?_⟩
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [bind_ok_iff]
  refine ⟨MAGIC_MARKET, s, ok_u32 H.claimPre.mktMagic, ?_⟩
  rw [bind_ok_iff]
  refine ⟨true, s, rfl, ?_⟩
  simp only [↓reduceIte]
  rw [bind_ok_iff]
  refine ⟨500, s, ok_u64 H.mktRew, ?_⟩
  rw [bind_ok_iff]
  refine ⟨0, s, ok_u8 H.mktStatus, ?_⟩
  simp only [show (500 : UInt64) > 0 by decide, ↓reduceIte]
  refine (bind_ok_iff ..).mpr ⟨10, s, ok_u64 H.preQ,
    (bind_ok_iff ..).mpr ⟨STACK_MEM_HI - 56, s1, hAl,
    (bind_ok_iff ..).mpr ⟨(), s2, h1,
    (bind_ok_iff ..).mpr ⟨(), s3, h2,
    (bind_ok_iff ..).mpr ⟨(), s4, h3,
    (bind_ok_iff ..).mpr ⟨(), s5, h4,
    (bind_ok_iff ..).mpr ⟨(), s6, h5,
    (bind_ok_iff ..).mpr ⟨(), s7, h6,
    (bind_ok_iff ..).mpr ⟨(), sMid, h7,
    (bind_ok_iff ..).mpr ⟨0, sMid, ok_u8 hBumpM,
    (bind_ok_iff ..).mpr ⟨(), t, hCpiRun,
    (bind_ok_iff ..).mpr ⟨510, t, ok_u64 hDst',
    (bind_ok_iff ..).mpr ⟨500, t, rfl, ?_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  simpa only [show (!true || ((0 : UInt8) == STATUS_RESOLVED)) = false by decide] using hTail

end Percolator.Verify.AbstractRewardOpenWitnessStartDisp

#print axioms Percolator.Verify.AbstractRewardOpenWitnessStartDisp.startEpoch_disp_of_seq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessStartDisp."
