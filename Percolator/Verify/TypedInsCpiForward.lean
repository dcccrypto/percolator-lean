import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.Specs
import LeanSVM.Verify.TxBuilderAuto
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.TxCpiFrameAuto
import LeanSVM.Verify.CpiStageTactic
import LeanSVM.Verify.SymExec
import Percolator.InsuranceModule
/-! Constructive forward building blocks for `InsuranceModule.handleWithdrawK`: the 10-account
    parse chain and the PDA-signed 7-account `cpiWithdrawInsurance` CPI
    (via `CpiStaging.signed_one`). -/
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep TxBuilderAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.TxCpiFrameAuto Percolator Percolator.InsuranceModule
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub stackOnly_preserves_readU64
  stackOnly_preserves_readPubkey stackOnly_of_memEqOutside)
namespace Percolator.Verify.TypedInsCpiForward
/-- Ten-account `parseIxOnly` + `nextCursor` chain on a transaction slot bundle. -/
theorem fwd_parse10 {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas signers ix pid n) (len : 10 ≤ metas.length) :
    Input.parseIxOnly ACC_MEM_LO b.sPre =
      .ok (UInt64.ofNat metas.length, b.slotPtr 0, ixSlice b, b.progIdPtr) b.sPre ∧
    ∀ i, i < 9 → AccountView.nextCursor (b.slotPtr i) b.sPre = .ok (b.slotPtr (i + 1)) b.sPre :=
  ⟨parseIxOnly_ok b, fun _ hi => b.nextCursor_at (by omega)⟩
/-- State-level twin of `fwd_parse10` for any `ValidSerializedInput` with at least ten accounts. -/
theorem fwd_parse10_valid {s : SvmState} {input : Ptr} {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen) (len : 10 ≤ accs.length) :
    Input.parseIxOnly input s = .ok (UInt64.ofNat accs.length, accPtr input accs 0,
      { ptr := afterAccsPtr input accs + 8, len := ixLen }, afterAccsPtr input accs + 8 + ixLen) s ∧
    ∀ i, i < 9 → AccountView.nextCursor (accPtr input accs i) s = .ok (accPtr input accs (i + 1)) s :=
  ⟨hv.parseIxOnly_valid, fun _ hi => hv.nextCursor_at (by omega)⟩
/-- The seven CPI meta entries of `cpiWithdrawInsurance` (`pool` is the only signer). -/
def withdrawEntries (dex mkt pool destTok mint vault tokProg : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]

/-- Core asks the same four accounts to be writable for each kind of pool withdrawal.
    Only the pool authority signs. -/
theorem withdrawRights {s : SvmState} {dex mkt pool dest mint vault token : AccountView}
    (wr : ∀ a ∈ [dex, mkt, dest, vault], SplTokenSpecs.accCallerWritable s a = true) :
    ∀ e ∈ withdrawEntries dex mkt pool dest mint vault token,
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable s e.1 = true) ∧ (e.2.2 ≠ 0 → e.1 = pool) := by
  simpa [withdrawEntries] using wr

/-! ### PDA seed group -/
/-- Signer-seed bytes `tag ++ market ++ cooldown ++ [delay if nonzero] ++ bump` of `writeInsPoolPdaSeedsD`. -/
abbrev insSeedBytes (tag : UInt64) (market : Pubkey) (cooldown delay : UInt64) (bump : UInt8) : List UInt8 :=
  u64ToLeBytes tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++
    (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]
private theorem oneSeedByte (m : UInt64 → UInt8) (a : UInt64) : memReadBytes m a 1 = [m a] := rfl
private theorem nz16 {p : Ptr} (hp : 0 < p.toNat) : (p == 0) = false :=
  beq_eq_false_iff_ne.mpr fun e => by simp [e] at hp
private theorem readOtherSeedWord {st : SvmState} {b k j v : UInt64} (hb : b.toNat + 176 ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ 176) (hj : j.toNat + 8 ≤ 176) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  simp only [spansDisjoint, ek, ej, UInt64.reduceToNat]
  omega
/-- Caller metadata and config preserved by `writeInsPoolPdaSeedsD`. -/
theorem poolSeed_cfg {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    s'.callerProgramId = s.callerProgramId ∧ s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 loadU64 rawLoadU64 storeU64 rawStoreU64
    storeU8 rawStoreU8 at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure] at h
  split at h
  all_goals
    cases h
    exact ⟨rfl, rfl, rfl⟩
theorem poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState} (hNe : sbuf ≠ 0)
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (∀ {lo hi s₀}, lo.toNat ≤ sbuf.toNat → sbuf.toNat + 176 ≤ hi.toNat → CpiScratchFrame lo hi s₀ s →
      CpiScratchFrame lo hi s₀ s') ∧ CpiStaging.CfgKept s s' ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧ ∀ {s₀ : SvmState},
      memEqOutside s.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat) → decodeSignerSeedGroup s'.mem
      (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 80 + 8)).toNat = some (insSeedBytes tag (readPubkey s₀ mk)
      (s₀.readU64 cd) (s.readU64 dl) bump) := by
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := Nat.le_trans hB (by decide)
  have n8 : 0 < (sbuf + 8).toNat := by svm_frame_arith
  have hm1 := hMk.1
  have hc1 := hCd.1
  have hDl1 := hDl.1
  have hDl2 := hDl.2
  have hShi : 0 < STACK_MEM_HI.toNat := by decide
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    have fr : memEqOutside s'.mem s.mem (inSpanNat sbuf 176) := by svm_frame_close
    have r0 : s'.readU64 sbuf = tag := by svm_frame_close
    have rb : s'.mem (sbuf + 8) = bump := (by svm_frame_close : s'.readU8 (sbuf + 8) = bump)
    have rk : readPubkey s' mk = readPubkey s mk := by svm_frame_close
    have rc : s'.readU64 cd = s.readU64 cd := by svm_frame_close
    have rd : s'.readU64 dl = s.readU64 dl := by svm_frame_close
    first
    | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨fun l h sc => sc.step rfl rfl rfl rfl rfl rfl rfl fr fun x hx => by
      unfold inSpanNat at hx
      omega, ⟨rfl, rfl, rfl⟩, fr, fun base => ?_⟩
    have hB0 := stackOnly_of_memEqOutside base
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same,
      decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, UInt64.reduceToNat,
      memReadBytes_8_eq_u64ToLeBytes, oneSeedByte, rb, memReadBytes_32_eq_pubkeyToBytes, r0, rd,
      rk.trans (stackOnly_preserves_readPubkey hB0 hMk), rc.trans (stackOnly_preserves_readU64 hB0 hCd),
      beq_eq_false_iff_ne.mpr hNe, nz16 (p := mk) (by omega), nz16 (p := cd) (by omega),
      nz16 (p := dl) (by omega), nz16 n8]
    simp [hc, MAX_PDA_SEED_LEN, insSeedBytes]
theorem poolSeedShape {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (s'.readU64 (sbuf + 80 + 8) = 4 ∨ s'.readU64 (sbuf + 80 + 8) = 5) ∧ s'.readU64 (sbuf + 80) ≠ 0 := by
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := Nat.le_trans hB (by decide)
  have n16 : (sbuf + 16).toNat = sbuf.toNat + 16 := by svm_frame_arith
  have n96 : (sbuf + 96).toNat = sbuf.toNat + 96 := by svm_frame_arith
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    first
    | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same, ne_eq]
    refine ⟨by simp, fun z => ?_⟩
    have := congrArg UInt64.toNat z
    simp [n16, n96] at this
theorem seeds_ok (sbuf mk cd dl : Ptr) (bump : UInt8) (tag : UInt64) (s : SvmState) :
    ∃ s', writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s' := by
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5
  dsimp only [Bind.bind, SolanaM.bind, loadU64, rawLoadU64]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- A decoded 4/5-seed signer group whose hash is the key makes `cpiSignedBySeeds` true. -/
theorem signed_of_seeds {u : SvmState} {key groups : Ptr} {k : Pubkey} {bytes : List UInt8}
    (hG : groups ≠ 0) (hArr : u.readU64 groups ≠ 0)
    (hCnt : u.readU64 (groups + 8) = 4 ∨ u.readU64 (groups + 8) = 5)
    (hDec : decodeSignerSeedGroup u.mem (u.readU64 groups) (u.readU64 (groups + 8)).toNat = some bytes)
    (hLen : u.callerProgramId.length = 32) (hKey : memReadBytes u.mem key 32 = pubkeyToBytes k)
    (hPda : pdaDerive bytes u.callerProgramId = pubkeyToBytes k) (hOff : ConcreteIsOffCurvePda k) :
    cpiSignedBySeeds u.mem u.callerProgramId key groups 1 = true :=
  cpiSignedBySeeds_of_decoded hG (hCnt.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)) (fun _ => hArr)
    hLen (memReadU64_eq_readU64 ..) (memReadU64_eq_readU64 ..) hDec (hPda.trans hKey.symm)
    (hPda.symm ▸ (concreteIsOffCurvePda_iff_isOffCurveBytes k).mp hOff)

/-! ### Constructive forward existence of `cpiWithdrawInsurance` -/
/-- CPI buffer layout of `cpiWithdrawInsurance` when the caller stack pointer is `sp`. -/
def withdrawLayout (sp : Ptr) (dex mkt pool destTok mint vault tokProg : AccountView) : CpiBufLayout :=
  metasFirstLayout (sp - 736) (withdrawEntries dex mkt pool destTok mint vault tokProg)
    [dex, mkt, pool, destTok, mint, vault, tokProg] (sp - 736 + 560 + 80) 1
open LeanSVM.Verify.CheckedDispatch (seq_ok)
/-- Forward existence for the PDA-signed 7-account `WithdrawInsurance`/`WithdrawBuffer` CPI: when the callee
    contract succeeds on the exact marshalled invocation (and, in committed mode, passes
    `cpiCommittedWritebackOk`), `cpiWithdrawInsurance` returns `.ok` with the exact Agave writeback
    (`CpiForwardSpec`) and the marshalled instruction data `[op] ++ amount_le`. -/
theorem cpiWithdrawInsurance_exists {s : SvmState}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {accs7 mk cd dl : Ptr}
    {amount : UInt64} {bump op : UInt8} {tag : UInt64}
    (table : s.readU64 (accs7 + 0) = dex ∧ s.readU64 (accs7 + 8) = mkt ∧ s.readU64 (accs7 + 16) = pool ∧
      s.readU64 (accs7 + 24) = destTok ∧ s.readU64 (accs7 + 32) = mint ∧ s.readU64 (accs7 + 40) = vault ∧
      s.readU64 (accs7 + 48) = tokProg)
    (room : StackRoom s 736) (bufNz : (736 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (wDex : SplTokenSpecs.accCallerWritable s dex = true) (wMkt : SplTokenSpecs.accCallerWritable s mkt = true)
    (wDest : SplTokenSpecs.accCallerWritable s destTok = true)
    (wVault : SplTokenSpecs.accCallerWritable s vault = true)
    (slotsOk : ∀ e ∈ withdrawEntries dex mkt pool destTok mint vault tokProg,
      AgaveAuto.CallerSlotConsistent s e.1 (e.2.1 != 0))
    (hMk : inAccMem mk 32) (hCd : inAccMem cd 8) (hDl : inAccMem dl 8)
    (callerLen : s.callerProgramId.length = 32)
    (pda : pdaDerive (insSeedBytes tag (readPubkey s mk) (s.readU64 cd) (s.readU64 dl) bump) s.callerProgramId =
      pubkeyToBytes (accKey s pool))
    (offCurve : ConcreteIsOffCurvePda (accKey s pool))
    (noBase : s.cpiBaselineMem = none)
    (callee : ∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call
        percProg ⟨s.stackSp - 736 + 544, 9⟩ (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).entries
        (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).views →
      memReadBytes u.mem ((withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
        [op] ++ u64ToLeBytes amount →
      Admitted s u (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call) :
    let L := withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg
    ∃ u t, cpiWithdrawInsurance percProg accs7 amount mk cd dl bump op tag s = .ok () t ∧
      CpiForwardSpec s u t L.call percProg ⟨s.stackSp - 736 + 544, 9⟩ L.entries L.views 736 ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes amount ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold withdrawLayout at callee ⊢
  generalize hbuf : s.stackSp - 736 = buf at callee ⊢
  intro L
  have bg : CpiScratchBudget s 736 buf := hbuf ▸ CpiScratchBudget.of_room room bufNz
  obtain ⟨hAlloc, -, -⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 736) rfl room bufNz hbuf
  have fit : L.Fits buf s.stackSp := bg.fits_metasFirst (entries := L.entries) (views := L.views)
    (groups := buf + 560 + 80) (count := 1) (by decide : 40 + 16 * 7 + 56 * 7 ≤ (736 : UInt64).toNat)
    (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, -, scX, cfgX, metasR, infosR, hdrR, bytesR, -, flagsX⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) percProg op amount bg fit mems rfl rfl rfl
      (by decide) (by decide : 40 + 16 * 7 ≤ 544) (by decide : 152 + 56 * 7 ≤ 544) (by decide)
  obtain ⟨sS, hS⟩ := seeds_ok (buf + 560) mk cd dl bump tag sX
  have bN := bg.hi0 (w := 736) (Nat.le_refl _)
  have bNw : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have bn : buf.toNat + 736 = s.stackSp.toNat := by
    have h1 := bg.bNat
    have h2 := room.1
    change buf.toNat = s.stackSp.toNat - 736 at h1
    omega
  have hB : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by svm_frame_arith
  have bnz : buf + 560 ≠ 0 := bg.off_ne_zero (k := 560) (by decide)
  have base : memEqOutside sX.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    scX.agreeAbove x (Nat.le_trans room.2 (Nat.not_lt.mp hx))
  obtain ⟨scT, cfgS, fr, dec⟩ := poolSeedGroup bnz hB hMk hCd ⟨Nat.le_trans (by omega) hDl.1, hDl.2⟩ hS
  obtain ⟨hCnt, hArr⟩ := poolSeedShape hB hS
  have scS : CpiScratchFrame buf s.stackSp s sS := scT (by svm_frame_arith) (by svm_frame_arith) scX
  have baseS : memEqOutside sS.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := fun x hx =>
    scS.agreeAbove x (Nat.le_trans room.2 (Nat.not_lt.mp hx))
  have gnz : buf + 560 + 80 ≠ 0 := fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith)
  have signed : cpiSignedBySeeds sS.mem sS.callerProgramId pool.keyPtr (buf + 560 + 80) 1 = true :=
    signed_of_seeds gnz hArr hCnt (dec base)
      (scS.caller ▸ callerLen) ((memReadBytes_32_eq_pubkeyToBytes sS pool.keyPtr).trans (congrArg pubkeyToBytes
        (stackOnly_preserves_readPubkey (stackOnly_of_memEqOutside baseS)
          (inAccMem_sub (mems pool (by simp)) (by decide)))))
      (by
        rw [scS.caller, stackOnly_preserves_readU64 (stackOnly_of_memEqOutside base) hDl]
        exact pda)
      offCurve
  have hlen : ([op] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have beforeData : L.Fits buf (buf + 544) := CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by
    change buf.toNat + 40 + 16 * 7 + 56 * 7 ≤ _
    rw [bg.off_toNat (by decide)]
    exact Nat.le_refl _) (by svm_frame_arith) fit.metasCount fit.viewsCount
  obtain ⟨metasS, infosS, hdrS, bytesS, flags⟩ := CpiStaging.afterSeeds (L := L) (program := percProg)
    (payload := [op] ++ u64ToLeBytes amount) (seeds := buf + 560) (width := 176) beforeData
    (by rw [hlen]
        svm_frame_arith) fr metasR infosR hdrR bytesR (flagsX (by simp [L, metasFirstLayout, withdrawEntries]))
  have wireS : CpiInvokeSpec s sS L.call percProg ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices scS metasS infosS hdrS
  have bytes := wireS.bytes_of_ready_len bytesS hlen
  obtain ⟨t, hSys, spec⟩ := CpiStaging.signed_one (auth := pool) bg fit scS wireS hdrS.2.2.1 rfl
    signed flags rfl mems callerSlots nodup slotsOk
    (withdrawRights (by simp [wDex, wMkt, wDest, wVault]))
    ((cfgS.1.trans cfgX.1).trans noBase) (callee sS scS.txAlloc wireS bytes)
  refine ⟨sS, t, ?_, spec, bytes, cfgS.2.2.trans cfgX.2.2⟩
  unfold cpiWithdrawInsurance
  have l64 {α : Type} (p o : Ptr) (f : UInt64 → SolanaM α) (st : SvmState) :
      (loadU64 p o >>= f) st = f (st.readU64 (p + o)) st := rfl
  rw [l64, table.1, l64, table.2.1, l64, table.2.2.1, l64, table.2.2.2.1,
    l64, table.2.2.2.2.1, l64, table.2.2.2.2.2.1, l64, table.2.2.2.2.2.2]
  dsimp only
  simp only [u64_add_assoc, UInt64.reduceAdd]
  refine (bind_ok_iff ..).mpr ⟨buf, _, hAlloc, ?_⟩
  have run := seq_ok hOp (seq_ok hM (seq_ok hI (seq_ok hX (seq_ok hS hSys))))
  simp only [L, metasFirstLayout, withdrawEntries, writeMetasList, writeInfosList, bind_assoc,
    pure_bind, u64_add_assoc, UInt64.reduceAdd] at run
  exact run

end Percolator.Verify.TypedInsCpiForward
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsCpiForward."
