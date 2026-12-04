import Percolator.Verify.ChainLift
import Percolator.Verify.ChainOpInsSwaps

/-!
# Target-Tx Preservation for Insurance SPL-CPI Opcodes (Ops 8 & 9)

Proves `ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost)` directly on
`serializeTx c metas signers ix df.percProgId` under `defaultCpiHandler` (ZERO assumed
CPI laws, ZERO `sorry`) for Op 8 (`targetTx_op8_ok`) and Op 9 (`targetTx_op9_ok`).
-/

namespace Percolator.Verify.ChainTargetSpl2

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainSplCpi Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames Percolator.Verify.ChainOpInsSwaps
open Percolator.Verify.ChainCommit Percolator.Verify.ChainLift

/-! ===========================================================================
    SECTION 0: SHARED SLOT, REWARD-BPS & OP-8/OP-9 EXTRACTION HELPERS
    =========================================================================== -/

local macro "peel1" k:ident lem:term : tactic =>
  `(tactic| (obtain ⟨_, _s, _h, _k⟩ := bind_ok_elim $k; have _ := $lem _h; subst _s; clear $k; have $k := _k; clear _k))
local macro "peel2" k:ident lem:term : tactic =>
  `(tactic| (obtain ⟨_, _s, _h, _k⟩ := bind_ok_elim $k; have ⟨_, _⟩ := $lem _h; subst _s; clear $k; have $k := _k; clear _k))
local macro "peelF" k:ident lem:term : tactic =>
  `(tactic| (obtain ⟨_, _s, _h, _k⟩ := bind_ok_elim $k; have ⟨_, _⟩ := $lem _h; subst _s; clear $k; have $k := _k; clear _k))

private theorem idx_ne_of_sz_ne {c : Chain} {metas : List TxAccMeta} {i j : Nat} {hi : i < metas.length} {hj : j < metas.length} {m n : Nat}
    (h1 : (c.acctOrEmpty (metas[i]'hi).key).data.size = m) (h2 : (c.acctOrEmpty (metas[j]'hj).key).data.size = n) (hne : m ≠ n) : i ≠ j :=
  fun h => by subst h; rw [h1] at h2; exact hne h2

private theorem idx_ne_of_acct_sz {c : Chain} {metas : List TxAccMeta} {k : Pubkey} {a : ChainAcct} {j i : Nat} {hj : j < metas.length} {hi : i < metas.length} {m n : Nat}
    (hAcc : c.accts k = some a) (hkj : (metas[j]'hj).key = k) (h1 : a.data.size = m) (h2 : (c.acctOrEmpty (metas[i]'hi).key).data.size = n) (hne : m ≠ n) : j ≠ i :=
  fun h => by subst h; unfold Chain.acctOrEmpty at h2; rw [hkj, hAcc, h1] at h2; exact hne h2

private theorem accPtr_ne_of_idx_ne (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) (hne : i ≠ j)
    (hndI : ((txAccSpecs c metas signers)[i]'(by rw [txAccSpecs_length]; exact hi)).isDup = false)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) :
    accPtr ACC_MEM_LO (txAccSpecs c metas signers) i ≠ accPtr ACC_MEM_LO (txAccSpecs c metas signers) j := fun h => by
  have h1 := (slotInfo c metas signers ix progId hB hi hndI).2.2.2.1; have h2 := (slotInfo c metas signers ix progId hB hj hndJ).2.2.2.1
  rw [h, h2] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hi hj hne hndI hndJ h1.symm

private theorem slot_not_in_other_data (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k)
    (hndJ : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false)
    (hndK : ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false)
    (n : Nat) (hle : n ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) {x : UInt64}
    (h1 : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat)
    (h2 : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size) :
    ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) n x :=
  fun hin => (slot_disj_other_nonDup c metas signers ix progId hB hj hk hne hndJ hndK x h1 h2).1 (by unfold inSpanNat at hin ⊢; omega)

private theorem ite_loadU8_pure_bind_ok {c : Prop} [Decidable c] {base off : Ptr} {d0 : UInt8}
    {k : UInt8 → SolanaM Unit} {s s' : SvmState}
    (h : (if c then (do let v ← loadU8 base off; k v) else (do let v ← pure d0; k v)) s = .ok () s') :
    k (if c then s.readU8 (base + off) else d0) s = .ok () s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    obtain ⟨v, st, hv, hk⟩ := bind_ok_elim h; have ⟨hv', hst⟩ := UserSecurity.loadU8_ok_pure hv; subst hv'; subst hst; exact hk
  · simp only [hc, ↓reduceIte] at h ⊢; exact h

private theorem ite_pure_loadU64_bind_ok {c : Bool} {base off : Ptr} {d0 : UInt64}
    {k : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then (do let v ← pure d0; k v) else (do let v ← loadU64 base off; k v)) s = .ok () s') :
    k (if c = true then d0 else s.readU64 (base + off)) s = .ok () s' := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨v, st, hv, hk⟩ := bind_ok_elim h; have ⟨hv', hst⟩ := UserSecurity.loadU64_ok_pure hv; subst hv'; subst hst; exact hk
  · simp only [↓reduceIte] at h ⊢; exact h

/-- **Op 8 (`handleDepositInsurance`) Donate-Frame or Existing-Receipt Owner-Signer Lemma**:
    Directly on compiled `Program.handleDepositInsurance`:
      - If `donate ≠ 0`: writes ONLY `dex.{vaultBalance, totalInsurance}`, `mkt.insurance`,
        `lpTok.{amount, delegate}`, and `vaultPda.amount` (NEVER touches any `InsReceipt`!).
      - If `donate = 0`: whenever `receipt.magic = MAGIC_INSURANCE`, `lp` MUST sign AND
        `lp.key = receipt.owner`! -/
theorem op8_donate_frame_or_owner_signer {input : Ptr} {s s' : SvmState}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler)
    (h : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (lp + ABI.accIsSignerOffset) ≠ 0 ∧
      s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size ∧
      s.readU32 (AccountView.dataPtr dex) = MAGIC_DEX ∧
      s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size ∧
      s.readU32 (AccountView.dataPtr mkt) = MAGIC_MARKET ∧
      (((UserSecurity.SplTokAcc s lpTok ∧ UserSecurity.SplTokAcc s vaultPda ∧ UserSecurity.ValidAccBuf dex DexOff.size →
        UserSecurity.ValidAccBuf mkt MktOff.size →
        ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr dex + DexOff.totalInsurance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr mkt + MktOff.insurance) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr vaultPda + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
          ¬ UserSecurity.inSpan (AccountView.dataPtr lpTok + 72) 57 a →
          s'.mem a = s.mem a) ∧
        (UserSecurity.SplTokAcc s lpTok ∧ UserSecurity.SplTokAcc s vaultPda)) ∨
       (s.readU32 (AccountView.dataPtr receipt) = MAGIC_INSURANCE →
         UserSecurity.readPubkey s (AccountView.keyPtr lp) =
           UserSecurity.readPubkey s (AccountView.dataPtr receipt + InsOff.owner))) := by
  unfold Program.handleDepositInsurance at h
  obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k0⟩ := bind_ok_elim h
  have hs0 := UserSecurity.parse8_ok_pure h0; subst s0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hLpSig⟩ := UserSecurity.requireSigner_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k0
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _, hDexLen, hDexMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _, hMktLen, hMktMag⟩ := UserSecurity.checkOwnedMagic_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _⟩ := UserSecurity.requireKeyEq_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hTokId, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, hLpNeVp⟩ := UserSecurity.requireKeyNe_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU8_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
  obtain ⟨amt, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
  obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
  have k0 := ite_loadU8_pure_bind_ok k0
  generalize (if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) = donate at k0
  obtain ⟨dec, st, hDec, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU8_ok_pure hDec; subst st
  refine ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId,
    h0, hLpSig, hDexLen, hDexMag, hMktLen, hMktMag, ?_⟩
  by_cases hDon : (donate != 0) = true
  · left
    simp -zeta only [hDon, ↓reduceIte] at k0
    obtain ⟨_, s1, hCpi, k0⟩ := bind_ok_elim k0
    obtain ⟨_, s2, hA1, k0⟩ := bind_ok_elim k0; rw [prog_addU64At_ok_iff] at hA1; rcases hA1 with ⟨_, rfl⟩
    obtain ⟨_, s3, hA2, hA3⟩ := bind_ok_elim k0; rw [prog_addU64At_ok_iff] at hA2; rcases hA2 with ⟨_, rfl⟩
    rw [prog_addU64At_ok_iff] at hA3; rcases hA3 with ⟨_, rfl⟩
    have hSplStep := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s s1 rfl hTokId hCpi
    have hLtTok := hSplStep.2.1
    have hVpTok := hSplStep.2.2.1
    have hLtNeVp : lpTok ≠ vaultPda := fun heq => hLpNeVp (by rw [heq])
    have hCpiFrame := (hSplStep.2.2.2.2.2.2.1 hLtNeVp).2.2
    refine ⟨fun ⟨_, _, hDexBuf⟩ hMktBuf a haLo hDV hDI hMI hLtA hVpA hLtD => ?_, hLtTok, hVpTok⟩
    have hDD := UserSecurity.validAccBuf_dataPtr hDexBuf
    have hMD := UserSecurity.validAccBuf_dataPtr hMktBuf
    have hDV_NW : (AccountView.dataPtr dex + DexOff.vaultBalance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : DexOff.vaultBalance.toNat + 8 ≤ DexOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.vaultBalance (by omega)
      omega
    have hDI_NW : (AccountView.dataPtr dex + DexOff.totalInsurance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : DexOff.totalInsurance.toNat + 8 ≤ DexOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr dex) DexOff.totalInsurance (by omega)
      omega
    have hMI_NW : (AccountView.dataPtr mkt + MktOff.insurance).toNat + 8 ≤ 2 ^ 64 := by
      have hOff : MktOff.insurance.toNat + 8 ≤ MktOff.size.toNat := by decide
      have hAdd := UserSecurity.u64_add_toNat_noWrap (AccountView.dataPtr mkt) MktOff.insurance (by omega)
      omega
    rw [mem_writeU64_outside_span _ _ a _ hMI_NW hMI,
        mem_writeU64_outside_span _ _ a _ hDI_NW hDI,
        mem_writeU64_outside_span _ _ a _ hDV_NW hDV]
    exact hCpiFrame a haLo hLtA hVpA (Or.inr hLtD)
  · right
    simp -zeta only [hDon, Bool.false_eq_true, ↓reduceIte] at k0
    intro hRecMag
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    have k0 := ite_pure_loadU64_bind_ok k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireNonDup_ok_pure h1] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; rw [UserSecurity.requireWritable_ok_pure h1] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hst, _⟩ := UserSecurity.requireKeyEq_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; unfold AccountView.dataLen at h1; have ⟨_, hst⟩ := UserSecurity.rawLoadU64_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU64_ok_pure h1; subst st
    obtain ⟨mag, st, h1, k0⟩ := bind_ok_elim k0; have ⟨hmag, hst⟩ := UserSecurity.loadU32_ok_pure h1; subst st
    have hMagEq : mag = MAGIC_INSURANCE := by
      rw [hmag, show InsOff.magic = 0 from rfl, UInt64.add_zero]; exact hRecMag
    have hNeZ : (mag == 0) = false := by rw [hMagEq]; decide
    simp -zeta only [hNeZ, Bool.false_eq_true, ↓reduceIte] at k0
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.loadU32_ok_pure h1; subst st
    obtain ⟨_, st, h1, k0⟩ := bind_ok_elim k0; have ⟨_, hst⟩ := UserSecurity.require_ok_elim h1; subst st
    obtain ⟨_, st, h1, _⟩ := bind_ok_elim k0; have ⟨_, hOwnEq⟩ := UserSecurity.requireKeyEq_ok_pure h1
    exact hOwnEq

private theorem slot_key_ne_of_field_pk (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {k target : Pubkey} {a : ChainAcct} {j1 j2 : Nat} (off : UInt64)
    (hAcc : c.accts k = some a) (hj1 : j1 < metas.length) (hj2 : j2 < metas.length)
    (hnd1 : ((txAccSpecs c metas signers)[j1]'(by rw [txAccSpecs_length]; exact hj1)).isDup = false)
    (hnd2 : ((txAccSpecs c metas signers)[j2]'(by rw [txAccSpecs_length]; exact hj2)).isDup = false) (hFit : off.toNat + 32 ≤ a.data.size)
    (hLink : LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j1) + off) =
             LeanSVM.Verify.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j2)))
    (hFld : byteArrayReadPubkey a.data off.toNat = target) (hNe : (metas[j2]'hj2).key ≠ target) : (metas[j1]'hj1).key ≠ k := fun hEq => by
  have hOr : c.acctOrEmpty (metas[j1]'hj1).key = a := by unfold Chain.acctOrEmpty; rw [hEq, hAcc]
  have hPk := serializeTx_slot_readPubkey c metas signers ix progId hB hj1 hnd1 off.toNat (by rw [hOr]; exact hFit)
  rw [hOr, UInt64.ofNat_toNat] at hPk; exact hNe ((slotInfo c metas signers ix progId hB hj2 hnd2).2.2.2.1.symm.trans (hLink.symm.trans (hPk.trans hFld)))

private theorem rec_not_hit_of_owner_sig (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (hB : AgaveTxBounds c metas signers ix) {u rKey : Pubkey} {rA : ChainAcct} {jr jl : Nat}
    (hNotSig : u ∉ signers) (hRAcc : c.accts rKey = some rA) (hRSz0 : rA.data.size = InsOff.size.toNat)
    (hROwner : byteArrayReadPubkey rA.data InsOff.owner.toNat = u) (hjr : jr < metas.length) (hjl : jl < metas.length)
    (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false)
    (hndL : ((txAccSpecs c metas signers)[jl]'(by rw [txAccSpecs_length]; exact hjl)).isDup = false)
    (hLpSig : (serializeTx c metas signers ix progId).mem (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl + ABI.accIsSignerOffset) ≠ 0)
    (hOwnEq : UserSecurity.readPubkey (serializeTx c metas signers ix progId) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jl)) =
              UserSecurity.readPubkey (serializeTx c metas signers ix progId) (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr) + InsOff.owner)) :
    (metas[jr]'hjr).key ≠ rKey := fun hEq => by
  have hOr : c.acctOrEmpty (metas[jr]'hjr).key = rA := by unfold Chain.acctOrEmpty; rw [hEq, hRAcc]
  have hIl := slotInfo c metas signers ix progId hB hjl hndL
  have hPreROwn := serializeTx_slot_readPubkey c metas signers ix progId hB hjr hndR InsOff.owner.toNat (by rw [hOr, hRSz0]; decide)
  rw [hOr, UInt64.ofNat_toNat] at hPreROwn; exact hNotSig ((by rw [← hIl.2.2.2.1, readPubkey_eq_of_user hOwnEq, hPreROwn]; exact hROwner : (metas[jl]'hjl).key = u) ▸ hIl.2.2.2.2.2.2.2.1.mp hLpSig)

private theorem spl_slot_unchanged_of_mem253 (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (progId : Pubkey)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) {j : Nat} (hj : j < metas.length)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (hSz165 : (c.acctOrEmpty (metas[j]'hj).key).data.size = 165)
    (hAll : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) :
    let p := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j
    UserSecurity.splBalance (serializeTx c metas signers ix progId) p ≤ UserSecurity.splBalance sPost p ∧
    (∀ x, inSpanNat p 253 x → ¬ inSpan (AccountView.dataPtr p + 64) 8 x → sPost.mem x = (serializeTx c metas signers ix progId).mem x) := by
  have hI := slotInfo c metas signers ix progId hB hj hnd; rw [hSz165] at hI
  have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
  have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by
    rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
  refine ⟨?_, fun x hx _ => hAll x hx⟩; unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
  rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix progId) (by rw [h64]; omega) fun x hx =>
    hAll x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]; exact Nat.le_refl _

private theorem rewBps_slot_step (df : DeploymentFacts) (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) (hB : AgaveTxBounds c metas signers ix) (hRew0 : ChainDexMktRewBpsLe df c) {k : Pubkey} {j jm : Nat} (hj : j < metas.length) (hkj : (metas[j]'hj).key = k)
    (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false) (hWrt : metaIsWritable metas k)
    (hO : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hL : ∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hMMagPre : (serializeTx c metas signers ix df.percProgId).readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) = MAGIC_MARKET)
    (hData : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat → ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (j = jm → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x) → sPost.mem x = (serializeTx c metas signers ix df.percProgId).mem x)
    (hOwn : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).owner = df.percProgId)
    (hSz : (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data.size = MktOff.size.toNat)
    (hMag : byteArrayReadU32 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data MktOff.magic.toNat = MAGIC_MARKET) :
    (byteArrayReadU64 (readChainAcctFromSlot sPost k (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (c.acctOrEmpty k).executable).data MktOff.rewardBps.toNat).toNat ≤ BPS_DEN.toNat := by
  have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := Classical.byContradiction fun hne => slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hL hne hSz
  by_cases hM : j = jm
  · subst hM; have hI := slotInfo c metas signers ix df.percProgId hB hj hnd; have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
    have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
      rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
    exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hO hL hMMagPre
      (readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas signers ix df.percProgId) (a := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps)
        (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
          unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl
          exact hData hJSz x (by unfold inSpanNat; rw [hPDm, hJSz]; have : MktOff.size.toNat = 416 := rfl; omega) fun _ hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega) hOwn
  · exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hO, hL, fun x hx => hData hJSz x (by rw [hkj]; exact hx) (fun h => absurd h hM)⟩ hOwn hSz hMag

private theorem peel_donate_flag {ix : LeanSVM.ByteSlice} {s s' : SvmState} (jp : UInt8 → SolanaM Unit)
    (hIf : (if ix.len >= 10 then (do let d ← loadU8 ix.ptr 9; jp d) else (do let d ← pure 0; jp d)) s = .ok () s') :
    ∃ donate : UInt8, donate = (if ix.len >= 10 then s.readU8 (ix.ptr + 9) else 0) ∧ jp donate s = .ok () s' := by
  by_cases h10 : ix.len >= 10 <;> simp only [h10, ↓reduceIte] at hIf ⊢
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; have ⟨hv, _⟩ := UserSecurity.loadU8_ok_pure hd; subst sd; exact ⟨d, hv, kd⟩
  · obtain ⟨d, sd, hd, kd⟩ := bind_ok_elim hIf; cases hd; exact ⟨0, rfl, kd⟩

private theorem peel_fronted_flag {b : Bool} {p : Ptr} {s s' : SvmState} (jp : UInt64 → SolanaM Unit)
    (hIf : (if b then (do let f ← pure 0; jp f) else (do let f ← loadU64 p MktOff.insFronted; jp f)) s = .ok () s') :
    ∃ f : UInt64, jp f s = .ok () s' := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hIf
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure hf; subst sf; exact ⟨f, kf⟩
  · obtain ⟨f, sf, hf, kf⟩ := bind_ok_elim hIf; cases hf; exact ⟨0, kf⟩

private theorem peel_op8_rec_init {receipt lp mkt : AccountView} {mid : UInt64} {rMag : UInt32} {s s' : SvmState}
    (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hRNW : receipt.dataPtr.toNat + InsOff.size.toNat < 2 ^ 64) (jp : Unit → SolanaM Unit)
    (hIf : (if rMag == 0 then
        (do Program.zeroWordsLoop receipt.dataPtr 0 (InsOff.size >>> 3); storeU32 receipt.dataPtr InsOff.magic MAGIC_INSURANCE; storeU64 receipt.dataPtr InsOff.marketId mid
            pubkeyCopy (receipt.dataPtr + InsOff.owner) lp.keyPtr; let r ← pubkeyCopy (receipt.dataPtr + InsOff.market) mkt.keyPtr; jp r)
      else
        (do let m2 ← loadU32 receipt.dataPtr InsOff.magic; SolanaM.require (m2 == MAGIC_INSURANCE) PErr.invalidMagic
            Program.requireKeyEq lp.keyPtr (receipt.dataPtr + InsOff.owner) PErr.ownerMismatch; Program.requireKeyEq mkt.keyPtr (receipt.dataPtr + InsOff.market) PErr.marketMismatch
            let mid2 ← loadU64 receipt.dataPtr InsOff.marketId; let r ← SolanaM.require (mid2 == mid) PErr.marketMismatch; jp r)) s = .ok () s') :
    ∃ sR0 : SvmState, sR0.cpiHandler = s.cpiHandler ∧ sR0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ 2048 ≤ sR0.stackSp.toNat ∧
      (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat receipt.dataPtr InsOff.size.toNat x → sR0.mem x = s.mem x) ∧ jp () sR0 = .ok () s' := by
  let Rr : UInt64 → Prop := inSpanNat receipt.dataPtr InsOff.size.toNat
  by_cases hM0 : (rMag == 0) = true <;> simp only [hM0, Bool.false_eq_true, ↓reduceIte] at hIf
  · obtain ⟨_, r1, hr1, hIf⟩ := bind_ok_elim hIf; obtain ⟨_, r2, hr2, hIf⟩ := bind_ok_elim hIf; obtain ⟨_, r3, hr3, hIf⟩ := bind_ok_elim hIf
    obtain ⟨_, r4, hr4, hIf⟩ := bind_ok_elim hIf; obtain ⟨_, r5, hr5, kJp⟩ := bind_ok_elim hIf
    have q1 := (cfs_zeroWordsLoop_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (fun _ h => h) 11 0 (InsOff.size >>> 3) (by decide) (by decide)).2 s () r1 (by omega) hSpHi hr1
    have q2 := (cfs_storeU32_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r1 () r2 (by omega) (Nat.le_trans q1.2.2.1 hSpHi) hr2
    have q3 := (cfs_storeU64_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r2 () r3 (by omega) (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)) hr3
    have q4 := (cfs_pubkeyCopy_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r3 () r4 (by omega) (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi))) hr4
    have q5 := (cfs_pubkeyCopy_in (R := Rr) (sz := InsOff.size.toNat) (by omega) (by decide) (fun _ h => h)).2 r4 () r5 (by omega) (Nat.le_trans q4.2.2.1 (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)))) hr5
    exact ⟨r5, q5.1.trans (q4.1.trans (q3.1.trans (q2.1.trans q1.1))), Nat.le_trans q5.2.2.1 (Nat.le_trans q4.2.2.1 (Nat.le_trans q3.2.2.1 (Nat.le_trans q2.2.2.1 (Nat.le_trans q1.2.2.1 hSpHi)))),
      by have := q1.2.2.2.1; have := q2.2.2.2.1; have := q3.2.2.2.1; have := q4.2.2.2.1; have := q5.2.2.2.1; omega,
      fun x hx hNR => (q5.2.2.2.2 x hx hNR).trans ((q4.2.2.2.2 x hx hNR).trans ((q3.2.2.2.2 x hx hNR).trans ((q2.2.2.2.2 x hx hNR).trans (q1.2.2.2.2 x hx hNR)))), kJp⟩
  · peel2 hIf UserSecurity.loadU32_ok_pure; peel2 hIf UserSecurity.require_ok_elim; peelF hIf UserSecurity.requireKeyEq_ok_pure
    peelF hIf UserSecurity.requireKeyEq_ok_pure; peel2 hIf UserSecurity.loadU64_ok_pure; peel2 hIf UserSecurity.require_ok_elim; exact ⟨s, rfl, hSpHi, hSpLo, fun _ _ _ => rfl, hIf⟩

private theorem peel_op8_mint {totSh amt ins : UInt64} {sR0 s' : SvmState}
    (hSpLo0 : 2048 ≤ sR0.stackSp.toNat) (hSpHi0 : sR0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (jp : UInt64 → SolanaM Unit)
    (hIf : (if totSh == 0 then (do SolanaM.require (amt >= MIN_FIRST_INS_DEPOSIT) PErr.invalidParams; let m ← pure amt; jp m)
            else (do SolanaM.require (ins > 0) PErr.nonzeroState; let m ← Math.mulDiv64 amt totSh ins; jp m)) sR0 = .ok () s') :
    ∃ (minted : UInt64) (sR1 : SvmState), sR1.cpiHandler = sR0.cpiHandler ∧ sR1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      2000 ≤ sR1.stackSp.toNat ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sR1.mem x = sR0.mem x) ∧ jp minted sR1 = .ok () s' := by
  by_cases hT0 : (totSh == 0) = true <;> simp only [hT0, Bool.false_eq_true, ↓reduceIte] at hIf
  · peel2 hIf UserSecurity.require_ok_elim; obtain ⟨m, m2, hm2, kJp⟩ := bind_ok_elim hIf; cases hm2; exact ⟨amt, sR0, rfl, hSpHi0, by omega, fun _ _ => rfl, kJp⟩
  · peel2 hIf UserSecurity.require_ok_elim; obtain ⟨m, m2, hm2, kJp⟩ := bind_ok_elim hIf
    have qm := (cfs_mulDiv64 (R := fun _ => False) amt totSh ins).2 sR0 m m2 (by omega) hSpHi0 hm2
    exact ⟨m, m2, qm.1, Nat.le_trans qm.2.2.1 hSpHi0, by have := qm.2.2.2.1; omega, fun x hx => qm.2.2.2.2 x hx id, kJp⟩

private theorem op8_dex_and_vault_writable {input : Ptr} {s s' : SvmState}
    (hCpi : s.cpiHandler = defaultCpiHandler) (hSpLo : 2048 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hWf : TxSlotsWellFormed s input)
    (hSlotDisj : ∀ n acc0 ix progId, Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s →
      ∀ a b, UserSecurity.AccInTx n acc0 s a → UserSecurity.AccInTx n acc0 s b → s.mem b = ABI.nonDupMarker → a ≠ b →
        ACC_MEM_LO.toNat ≤ a.toNat ∧ (a.toNat < b.toNat ∨ b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat + 10240 ≤ a.toNat))
    (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 ∧ s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧
      s.mem tokProg = ABI.nonDupMarker ∧ LeanSVM.Verify.readPubkey s mkt.ownerPtr = LeanSVM.Verify.readPubkey s progId ∧
      (((if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) = 0) → s.mem receipt = ABI.nonDupMarker) := by
  unfold Program.handleDepositInsurance at hCall; obtain ⟨⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parse8_ok_pure h0; subst s0; obtain ⟨n, hP0, _, _, _, hRRec, hRLp, hRLT, hRMint, hRVp, hRTok⟩ := UserSecurity.parse8_reach h0
  peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndLp, _⟩ := perc_requireNonDup_ok h; subst a; obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndLT, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndMint, _⟩ := perc_requireNonDup_ok h; subst a; obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndVp, _⟩ := perc_requireNonDup_ok h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndTok, _⟩ := perc_requireNonDup_ok h; subst a; peel2 k UserSecurity.require_ok_elim; peel2 k UserSecurity.requireSigner_ok_pure
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h; subst a; peel1 k UserSecurity.requireWritable_ok_pure
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hMOwn, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a; peelF k UserSecurity.requireKeyEq_ok_pure
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h; subst a; peelF k UserSecurity.requireKeyNe_ok_pure
  peel2 k UserSecurity.loadU8_ok_pure; peel2 k UserSecurity.require_ok_elim; obtain ⟨amt, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a
  peel2 k UserSecurity.require_ok_elim; obtain ⟨donate, hDonEq, k⟩ := peel_donate_flag _ k; obtain ⟨dec, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  have ⟨hLpLo, hLpHi⟩ := (hWf n dex ix progId hP0).1 lp hRLp ndLp; have ⟨hLTLo, hLTHi⟩ := (hWf n dex ix progId hP0).1 lpTok hRLT ndLT
  have ⟨hMintLo, hMintHi⟩ := (hWf n dex ix progId hP0).1 mint hRMint ndMint; have ⟨hVpLo, hVpHi⟩ := (hWf n dex ix progId hP0).1 vaultPda hRVp ndVp; have ⟨hTokLo, hTokHi⟩ := (hWf n dex ix progId hP0).1 tokProg hRTok ndTok
  have hTokEq : LeanSVM.Verify.readPubkey s tokProg.keyPtr = splTokenProgId := congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : Pubkey)) hTokK
  have ⟨hVpWrt, hNdRecOf0⟩ : s.mem (vaultPda + ABI.accIsWritableOffset) ≠ 0 ∧ (donate = 0 → s.mem receipt = ABI.nonDupMarker) := by
    by_cases hDon : (donate != 0) = true <;> simp only [hDon, Bool.false_eq_true, ↓reduceIte] at k
    · obtain ⟨_, sX, hX, _⟩ := bind_ok_elim k
      exact ⟨defaultCpi_tokenTransferChecked_dst_writable tokProg lpTok mint vaultPda lp amt dec s sX hCpi (by omega) hSpHi hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokEq hX, fun h0 => absurd h0 (bne_iff_ne.mp hDon)⟩
    · peel2 k UserSecurity.loadU64_ok_pure; peel2 k UserSecurity.loadU64_ok_pure; peel2 k UserSecurity.loadU64_ok_pure; peel2 k UserSecurity.loadU64_ok_pure
      peel2 k UserSecurity.loadU64_ok_pure; peel2 k UserSecurity.loadU64_ok_pure; obtain ⟨_, k⟩ := peel_fronted_flag _ k; peel2 k UserSecurity.require_ok_elim
      obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨ndRec, _⟩ := perc_requireNonDup_ok h; subst a; peel1 k UserSecurity.requireWritable_ok_pure; peelF k UserSecurity.requireKeyEq_ok_pure
      obtain ⟨rLen, a, h, k⟩ := bind_ok_elim k; have ⟨hrLenV, _⟩ := UserSecurity.loadU64_ok_pure h; subst a; obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨hrLenB, _⟩ := UserSecurity.require_ok_elim h; subst a
      have hRecLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsOff.size := by rw [← hrLenV]; exact beq_iff_eq.mp hrLenB
      peel2 k UserSecurity.loadU64_ok_pure; peel2 k UserSecurity.loadU32_ok_pure; have ⟨hRecLo, hRecHi⟩ := (hWf n dex ix progId hP0).1 receipt hRRec ndRec; have hRD := dataPtr_toNat (a := receipt) (by omega)
      obtain ⟨sR0, hCpi0, hSpHi0, hSpLo0, hMem0, kR0⟩ := peel_op8_rec_init hSpLo hSpHi (by rw [hRD]; rw [hRecLen] at hRecHi; omega) _ k
      obtain ⟨minted, sR1, hCpi1, hSpHi1, hSpLo1, hMem1, kR1⟩ := peel_op8_mint hSpLo0 hSpHi0 _ kR0; peel2 kR1 UserSecurity.require_ok_elim; obtain ⟨_, sX, hX, _⟩ := bind_ok_elim kR1
      have hMemR := fun x hx hNR => (hMem1 x hx).trans (hMem0 x hx hNR)
      have hHdrOut : ∀ (a : AccountView), UserSecurity.AccInTx n dex s a → s.mem a = ABI.nonDupMarker →
          ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 88 → ACC_MEM_LO.toNat ≤ x.toNat ∧ ¬ inSpanNat receipt.dataPtr InsOff.size.toNat x := fun a hRa ndA x hx1 hx2 => by
        have ⟨hALo, _⟩ := (hWf n dex ix progId hP0).1 a hRa ndA; refine ⟨by omega, fun hin => ?_⟩; unfold inSpanNat at hin; rw [hRD] at hin
        by_cases hEq : a = receipt
        · subst hEq; omega
        · have ⟨_, hD1⟩ := hSlotDisj n dex ix progId hP0 a receipt hRa hRRec ndRec hEq; have ⟨_, hD2⟩ := hSlotDisj n dex ix progId hP0 receipt a hRRec hRa ndA (Ne.symm hEq)
          rw [hRecLen] at hD1; have : InsOff.size.toNat = 88 := rfl; rcases hD1 with d1 | d1 <;> rcases hD2 with d2 | d2 <;> omega
      have hTokK2 := keyPtr_toNat (a := tokProg) (by omega)
      have hTokEqR : LeanSVM.Verify.readPubkey sR1 tokProg.keyPtr = splTokenProgId := by
        rw [readPubkey_eq_of_mem_agree (s1 := sR1) (s2 := s) (by rw [hTokK2]; omega) (by rw [hTokK2]; omega) fun x _ hx => by
          unfold inSpanNat at hx; rw [hTokK2] at hx; have ⟨hLo, hNot⟩ := hHdrOut tokProg hRTok ndTok x (by omega) (by omega); exact hMemR x hLo hNot]; exact hTokEq
      have hVpWrtR := defaultCpi_tokenTransferChecked_dst_writable tokProg lpTok mint vaultPda lp amt dec sR1 sX ((hCpi1.trans hCpi0).trans hCpi) (by omega) hSpHi1 hTokLo (by omega) hLTLo (by omega) hMintLo (by omega) hVpLo (by omega) hLpLo (by omega) hTokEqR hX
      have hV2 : (vaultPda + ABI.accIsWritableOffset).toNat = vaultPda.toNat + 2 := u64_add_toNat_noWrap (by have : ABI.accIsWritableOffset.toNat = 2 := rfl; omega)
      have ⟨hVLo, hVNot⟩ := hHdrOut vaultPda hRVp ndVp (vaultPda + ABI.accIsWritableOffset) (by rw [hV2]; omega) (by rw [hV2]; omega); rw [hMemR _ hVLo hVNot] at hVpWrtR; exact ⟨hVpWrtR, fun _ => ndRec⟩
  exact ⟨dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt, hVpWrt, ndTok, readPubkey_eq_of_user hMOwn, fun h0 => hNdRecOf0 (hDonEq.trans h0)⟩

private theorem op8_donate_spec {input : Ptr} {s s' : SvmState} {dex mkt receipt lp lpTok mint vaultPda tokProg : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hSplLaw : UserSecurity.SplTokenV1RuntimeLaw UserSecurity.ACC_MEM_LO s.cpiHandler) (hP8 : Input.parse8 input s = .ok (dex, mkt, receipt, lp, lpTok, mint, vaultPda, tokProg, ix, progId) s)
    (hDon : (if ix.len ≥ 10 then s.readU8 (ix.ptr + 9) else 0) ≠ 0) (hCall : Program.handleDepositInsurance input s = .ok () s') :
    ∃ amt : UInt64, UserSecurity.SplTokAcc s lpTok ∧
      (UserSecurity.ValidAccBuf dex DexOff.size → UserSecurity.ValidAccBuf mkt MktOff.size → UserSecurity.ValidAccBuf vaultPda UserSecurity.SPL_TOKEN_SIZE → UserSecurity.ValidAccBuf lpTok UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint dex.dataPtr DexOff.size mkt.dataPtr MktOff.size → UserSecurity.spansDisjoint dex.dataPtr DexOff.size vaultPda.dataPtr UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint dex.dataPtr DexOff.size lpTok.dataPtr UserSecurity.SPL_TOKEN_SIZE → UserSecurity.spansDisjoint mkt.dataPtr MktOff.size vaultPda.dataPtr UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.spansDisjoint mkt.dataPtr MktOff.size lpTok.dataPtr UserSecurity.SPL_TOKEN_SIZE →
       UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda + amt.toNat ∧
       (s'.readU64 (dex.dataPtr + DexOff.vaultBalance)).toNat = (s.readU64 (dex.dataPtr + DexOff.vaultBalance)).toNat + amt.toNat ∧
       UserSecurity.dexFiveSum s' dex.dataPtr = UserSecurity.dexFiveSum s dex.dataPtr + amt.toNat ∧
       s'.readU32 (dex.dataPtr + DexOff.magic) = s.readU32 (dex.dataPtr + DexOff.magic) ∧ UserSecurity.readPubkey s' (dex.dataPtr + DexOff.vaultPda) = UserSecurity.readPubkey s (dex.dataPtr + DexOff.vaultPda) ∧
       UserSecurity.MktMetaEq mkt.dataPtr s s' ∧ UserSecurity.MktInsOp8Nav mkt.dataPtr s s') := by
  unfold Program.handleDepositInsurance at hCall; obtain ⟨_, s0, h0, k⟩ := bind_ok_elim hCall; rw [hP8] at h0; cases h0
  peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok
  peel2 k perc_requireNonDup_ok; peel2 k perc_requireNonDup_ok; peel2 k UserSecurity.require_ok_elim; peel2 k UserSecurity.requireSigner_ok_pure; peel1 k UserSecurity.requireWritable_ok_pure; peel1 k UserSecurity.requireWritable_ok_pure
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a; obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, _, _, _⟩ := UserSecurity.checkOwnedMagic_ok_pure h; subst a
  peelF k UserSecurity.requireKeyEq_ok_pure; obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hTokK, _, _⟩ := UserSecurity.checkDexVaultAndMint_ok_pure h; subst a
  obtain ⟨_, a, h, k⟩ := bind_ok_elim k; have ⟨_, hLTNeVpK⟩ := UserSecurity.requireKeyNe_ok_pure h; subst a; peel2 k UserSecurity.loadU8_ok_pure; peel2 k UserSecurity.require_ok_elim
  obtain ⟨amt, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU64_ok_pure h; subst a; peel2 k UserSecurity.require_ok_elim
  obtain ⟨donate, hDonEq, k⟩ := peel_donate_flag _ k; obtain ⟨dec, a, h, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.loadU8_ok_pure h; subst a
  have hDonB : (donate != 0) = true := bne_iff_ne.mpr (hDonEq.symm ▸ hDon); simp only [hDonB, ↓reduceIte] at k; obtain ⟨_, sX, hX, k1⟩ := bind_ok_elim k
  have ⟨_, hTokLT, _, _, _, _, hXNe, _⟩ := hSplLaw.1 tokProg lpTok mint vaultPda lp amt dec s sX rfl hTokK hX; have ⟨_, hVpBalX, hXFrame⟩ := hXNe fun h => hLTNeVpK (by rw [h])
  obtain ⟨_, s1, ha1, k2⟩ := bind_ok_elim k1; have ⟨hNo1, hs1⟩ := UserSecurity.addU64At_ok_pure ha1
  obtain ⟨_, s2, ha2, k3⟩ := bind_ok_elim k2; have ⟨hNo2, hs2⟩ := UserSecurity.addU64At_ok_pure ha2; have ⟨hNo3, hs3⟩ := UserSecurity.addU64At_ok_pure k3
  refine ⟨amt, hTokLT, fun hBD hBM hBV hBLT hDM hDV hDLT hMV hMLT => ?_⟩
  have hDD := UserSecurity.validAccBuf_dataPtr hBD; have hMD := UserSecurity.validAccBuf_dataPtr hBM; have hVD := UserSecurity.validAccBuf_dataPtr hBV; have hLTD := UserSecurity.validAccBuf_dataPtr hBLT
  have hDSz : DexOff.size.toNat = 208 := rfl; have hMSz : MktOff.size.toNat = 416 := rfl; have h8 : (8 : UInt64).toNat = 8 := rfl
  have h160 : DexOff.vaultBalance.toNat = 160 := rfl; have h176 : DexOff.totalInsurance.toNat = 176 := rfl; have h224 : MktOff.insurance.toNat = 224 := rfl
  have h160D := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.vaultBalance (by omega); have h176D := UserSecurity.u64_add_toNat_noWrap dex.dataPtr DexOff.totalInsurance (by omega)
  have h224M := UserSecurity.u64_add_toNat_noWrap mkt.dataPtr MktOff.insurance (by omega); have hMD' : UserSecurity.spansDisjoint mkt.dataPtr MktOff.size dex.dataPtr DexOff.size := by unfold UserSecurity.spansDisjoint at hDM ⊢; exact hDM.symm
  have hSD : ∀ {b1 s1 b2 s2 : UInt64}, b1.toNat + s1.toNat < 2 ^ 64 → b2.toNat + s2.toNat < 2 ^ 64 → UserSecurity.spansDisjoint b1 s1 b2 s2 →
      ∀ (o1 l1 o2 l2 : UInt64), o1.toNat + l1.toNat ≤ s1.toNat → o2.toNat + l2.toNat ≤ s2.toNat → ∀ x, UserSecurity.inSpan (b1 + o1) l1 x → ¬ UserSecurity.inSpan (b2 + o2) l2 x :=
    fun {b1 _ b2 _} hB1 hB2 hD o1 l1 o2 l2 hf1 hf2 x hx1 hx2 => by
      have h1 := UserSecurity.u64_add_toNat_noWrap b1 o1 (by omega); have h2 := UserSecurity.u64_add_toNat_noWrap b2 o2 (by omega)
      unfold UserSecurity.inSpan at hx1 hx2; unfold UserSecurity.spansDisjoint at hD; rw [h1] at hx1; rw [h2] at hx2; rcases hD with d | d <;> omega
  have hDexX := fun (off len : UInt64) (hf : off.toNat + len.toNat ≤ 208) x (hx : UserSecurity.inSpan (dex.dataPtr + off) len x) =>
    hXFrame x (by have h1 := UserSecurity.u64_add_toNat_noWrap dex.dataPtr off (by omega); unfold UserSecurity.inSpan at hx; rw [h1] at hx; omega)
      (hSD hDD.2.2 hLTD.2.2 hDLT off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx) (hSD hDD.2.2 hVD.2.2 hDV off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx)
      (Or.inr (hSD hDD.2.2 hLTD.2.2 hDLT off len 72 57 hf (by decide) x hx))
  have hFr : ∀ a : UInt64, UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat → ¬ UserSecurity.inSpan (dex.dataPtr + DexOff.vaultBalance) 8 a → ¬ UserSecurity.inSpan (dex.dataPtr + DexOff.totalInsurance) 8 a →
      ¬ UserSecurity.inSpan (mkt.dataPtr + MktOff.insurance) 8 a → ¬ UserSecurity.inSpan (vaultPda.dataPtr + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a →
      ¬ UserSecurity.inSpan (lpTok.dataPtr + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 a → ¬ UserSecurity.inSpan (lpTok.dataPtr + 72) 57 a → s'.mem a = s.mem a := fun a hLo h1 h2 h3 h4 h5 h6 => by
    rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h224M]; omega) h3, hs2, mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h176D]; omega) h2, hs1, mem_writeU64_of_not_inSpan' _ _ _ a (by rw [h160D]; omega) h1]; exact hXFrame a hLo h5 h4 (Or.inr h6)
  have hDFU := fun (off len : UInt64) (hf : off.toNat + len.toNat ≤ 208) (h1 : off.toNat + len.toNat ≤ 160 ∨ 168 ≤ off.toNat) (h2 : off.toNat + len.toNat ≤ 176 ∨ 184 ≤ off.toNat) x (hx : UserSecurity.inSpan (dex.dataPtr + off) len x) => by
    have hpo := UserSecurity.u64_add_toNat_noWrap dex.dataPtr off (by omega)
    exact hFr x (by unfold UserSecurity.inSpan at hx; rw [hpo] at hx; omega) (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h160D] at hin; omega)
      (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h176D] at hin; omega) (hSD hDD.2.2 hMD.2.2 hDM off len MktOff.insurance 8 hf (by decide) x hx)
      (hSD hDD.2.2 hVD.2.2 hDV off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx) (hSD hDD.2.2 hLTD.2.2 hDLT off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx) (hSD hDD.2.2 hLTD.2.2 hDLT off len 72 57 hf (by decide) x hx)
  have hMFU := fun (off len : UInt64) (hf : off.toNat + len.toNat ≤ 416) (h1 : off.toNat + len.toNat ≤ 224 ∨ 232 ≤ off.toNat) x (hx : UserSecurity.inSpan (mkt.dataPtr + off) len x) => by
    have hpo := UserSecurity.u64_add_toNat_noWrap mkt.dataPtr off (by omega)
    exact hFr x (by unfold UserSecurity.inSpan at hx; rw [hpo] at hx; omega) (hSD hMD.2.2 hDD.2.2 hMD' off len DexOff.vaultBalance 8 hf (by decide) x hx)
      (hSD hMD.2.2 hDD.2.2 hMD' off len DexOff.totalInsurance 8 hf (by decide) x hx) (fun hin => by unfold UserSecurity.inSpan at hx hin; rw [hpo] at hx; rw [h224M] at hin; omega)
      (hSD hMD.2.2 hVD.2.2 hMV off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx) (hSD hMD.2.2 hLTD.2.2 hMLT off len UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 hf (by decide) x hx) (hSD hMD.2.2 hLTD.2.2 hMLT off len 72 57 hf (by decide) x hx)
  have hVpBal' : UserSecurity.splBalance s' vaultPda = UserSecurity.splBalance s vaultPda + amt.toNat := by
    have hV64 := UserSecurity.u64_add_toNat_noWrap vaultPda.dataPtr UserSecurity.SPL_TOKEN_AMOUNT_OFF (by have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl; omega)
    unfold UserSecurity.splBalance; rw [readU64_eq_of_memEqRange (s1 := s') (s2 := sX) (by rw [hV64]; have : UserSecurity.SPL_TOKEN_AMOUNT_OFF.toNat = 64 := rfl; have : UserSecurity.SPL_TOKEN_SIZE.toNat = 165 := rfl; omega) fun x hx => by
      rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h224M]; omega) (fun h => hSD hMD.2.2 hVD.2.2 hMV MktOff.insurance 8 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) (by decide) x h hx),
          hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; omega) (fun h => hSD hDD.2.2 hVD.2.2 hDV DexOff.totalInsurance 8 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) (by decide) x h hx),
          hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; omega) (fun h => hSD hDD.2.2 hVD.2.2 hDV DexOff.vaultBalance 8 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) (by decide) x h hx)]]; exact hVpBalX
  have hVb' : (s'.readU64 (dex.dataPtr + DexOff.vaultBalance)).toNat = (s.readU64 (dex.dataPtr + DexOff.vaultBalance)).toNat + amt.toNat := by
    have hVbX := readU64_eq_of_memEqRange (by rw [h160D]; omega) (hDexX DexOff.vaultBalance 8 (by decide))
    rw [readU64_eq_of_memEqRange (s1 := s') (s2 := s1) (a := dex.dataPtr + DexOff.vaultBalance) (by rw [h160D]; omega) fun x hx => by
      rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h224M]; omega) (hSD hDD.2.2 hMD.2.2 hDM DexOff.vaultBalance 8 MktOff.insurance 8 (by decide) (by decide) x hx),
          hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; omega) (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; rw [h160D] at hx; rw [h176D] at hin; omega)],
      hs1, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hVbX]
  have hIns' : (s'.readU64 (dex.dataPtr + DexOff.totalInsurance)).toNat = (s.readU64 (dex.dataPtr + DexOff.totalInsurance)).toNat + amt.toNat := by
    have hIS1 := readU64_eq_of_memEqRange (s1 := s1) (s2 := s) (a := dex.dataPtr + DexOff.totalInsurance) (by rw [h176D]; omega) fun x hx => by
      rw [hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; omega) (fun hin => by unfold inSpan at hx; unfold UserSecurity.inSpan at hin; rw [h176D] at hx; rw [h160D] at hin; omega)]; exact hDexX DexOff.totalInsurance 8 (by decide) x hx
    rw [readU64_eq_of_memEqRange (s1 := s') (s2 := s2) (a := dex.dataPtr + DexOff.totalInsurance) (by rw [h176D]; omega) fun x hx => by
      rw [hs3, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h224M]; omega) (hSD hDD.2.2 hMD.2.2 hDM DexOff.totalInsurance 8 MktOff.insurance 8 (by decide) (by decide) x hx)],
      hs2, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hIS1]
  have hMIns' : UserSecurity.mktIns s' mkt.dataPtr = UserSecurity.mktIns s mkt.dataPtr + amt.toNat := by
    have hMS2 := readU64_eq_of_memEqRange (s1 := s2) (s2 := s) (a := mkt.dataPtr + MktOff.insurance) (by rw [h224M]; omega) fun x hx => by
      rw [hs2, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h176D]; omega) (hSD hMD.2.2 hDD.2.2 hMD' MktOff.insurance 8 DexOff.totalInsurance 8 (by decide) (by decide) x hx),
          hs1, mem_writeU64_of_not_inSpan' _ _ _ x (by rw [h160D]; omega) (hSD hMD.2.2 hDD.2.2 hMD' MktOff.insurance 8 DexOff.vaultBalance 8 (by decide) (by decide) x hx)]
      exact hXFrame x (by unfold inSpan at hx; rw [h224M] at hx; omega) (hSD hMD.2.2 hLTD.2.2 hMLT MktOff.insurance 8 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) (by decide) x hx)
        (hSD hMD.2.2 hVD.2.2 hMV MktOff.insurance 8 UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by decide) (by decide) x hx) (Or.inr (hSD hMD.2.2 hLTD.2.2 hMLT MktOff.insurance 8 72 57 (by decide) (by decide) x hx))
    unfold UserSecurity.mktIns; rw [hs3, SvmState.readU64_writeU64_same, u64_add_toNat_noWrap (by omega), hMS2]
  have hDU64 := fun (off : UInt64) hf h1 h2 => readU64_eq_of_memEqRange (by rw [UserSecurity.u64_add_toNat_noWrap dex.dataPtr off (by omega)]; omega) (hDFU off 8 hf h1 h2)
  have hMU64 := fun (off : UInt64) hf h1 => readU64_eq_of_memEqRange (by rw [UserSecurity.u64_add_toNat_noWrap mkt.dataPtr off (by omega)]; omega) (hMFU off 8 hf h1)
  have hAccLoEq : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
  have hRd32 := fun {b sz : UInt64} (hLo : UserSecurity.ACC_MEM_LO.toNat ≤ b.toNat) (hHi : b.toNat + sz.toNat < 2 ^ 64) (off : UInt64) (hf : off.toNat + 4 ≤ sz.toNat) (hU : ∀ x, UserSecurity.inSpan (b + off) 4 x → s'.mem x = s.mem x) => by
    have hp := UserSecurity.u64_add_toNat_noWrap b off (by omega); exact readU32_eq_of_mem_agree (by rw [hp]; omega) (by rw [hp]; omega) fun x _ hx => hU x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (4 : UInt64).toNat = 4 := rfl; exact hx)
  have hRdPk := fun {b sz : UInt64} (hLo : UserSecurity.ACC_MEM_LO.toNat ≤ b.toNat) (hHi : b.toNat + sz.toNat < 2 ^ 64) (off : UInt64) (hf : off.toNat + 32 ≤ sz.toNat) (hU : ∀ x, UserSecurity.inSpan (b + off) 32 x → s'.mem x = s.mem x) => by
    have hp := UserSecurity.u64_add_toNat_noWrap b off (by omega); exact congrArg (fun k => (⟨k.w0, k.w1, k.w2, k.w3⟩ : UserSecurity.Pubkey)) <| readPubkey_eq_of_mem_agree (s1 := s') (s2 := s) (by rw [hp]; omega) (by rw [hp]; omega) fun x _ hx => hU x (by unfold UserSecurity.inSpan; unfold inSpanNat at hx; have : (32 : UInt64).toNat = 32 := rfl; exact hx)
  refine ⟨hVpBal', hVb', ?_, hRd32 hDD.2.1 hDD.2.2 DexOff.magic (by decide) (hDFU DexOff.magic 4 (by decide) (by decide) (by decide)), hRdPk hDD.2.1 hDD.2.2 DexOff.vaultPda (by decide) (hDFU DexOff.vaultPda 32 (by decide) (by decide) (by decide)),
    ⟨hRd32 hMD.2.1 hMD.2.2 MktOff.magic (by decide) (hMFU MktOff.magic 4 (by decide) (by decide)), hMFU MktOff.status 1 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; have : (1 : UInt64).toNat = 1 := rfl; omega),
     hRdPk hMD.2.1 hMD.2.2 MktOff.dex (by decide) (hMFU MktOff.dex 32 (by decide) (by decide)), hMU64 MktOff.rewardBps (by decide) (by decide)⟩, ?_,
    fun _ => ⟨by rw [hMU64 MktOff.totalInsShares (by decide) (by decide)]; exact Nat.le_refl _, by rw [hMIns', hMU64 MktOff.totalInsShares (by decide) (by decide)]; exact Nat.mul_le_mul_right _ (by omega)⟩⟩
  · unfold UserSecurity.dexFiveSum; rw [hDU64 DexOff.totalCapital (by decide) (by decide) (by decide), hIns', hDU64 DexOff.totalResidual (by decide) (by decide) (by decide), hDU64 DexOff.totalSurplus (by decide) (by decide) (by decide), hDU64 DexOff.totalRewards (by decide) (by decide) (by decide)]; omega
  · have h6 := UserSecurity.u64_add_toNat_noWrap mkt.dataPtr MktOff.maxFrontBps (by have : MktOff.maxFrontBps.toNat = 6 := rfl; omega)
    have h7 := u64_add_toNat_noWrap (a := mkt.dataPtr + MktOff.maxFrontBps) (b := 1) (by rw [h6]; have : MktOff.maxFrontBps.toNat = 6 := rfl; have : (1 : UInt64).toNat = 1 := rfl; omega)
    unfold SvmState.readU16; rw [hMFU MktOff.maxFrontBps 2 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; have : (2 : UInt64).toNat = 2 := rfl; omega),
      hMFU MktOff.maxFrontBps 2 (by decide) (by decide) _ (by unfold UserSecurity.inSpan; rw [h7]; have : (1 : UInt64).toNat = 1 := rfl; have : (2 : UInt64).toNat = 2 := rfl; omega)]

private theorem op9_dex_writable {input : Ptr} {s s' : SvmState} (hCall : Program.handleWithdrawInsurance input s = .ok () s') :
    ∃ (dex mkt receipt lp destTok mint vaultPda tokProg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseStrict8 input PErr.aliasedAccounts s = .ok (dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId) s ∧ s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleWithdrawInsurance at hCall; obtain ⟨⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall
  have _ := UserSecurity.parseStrict8_ok_pure h0; subst s0; peel2 k UserSecurity.require_ok_elim; peel2 k UserSecurity.requireSigner_ok_pure
  obtain ⟨_, _, h3, _⟩ := bind_ok_elim k; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h3; exact ⟨dex, mkt, receipt, lp, destTok, mint, vaultPda, tokProg, ix, progId, h0, hDWrt⟩

/-! ===========================================================================
    SECTION 1: OP 8 (`DepositInsurance`)
    =========================================================================== -/

/-- **Op 8 (`DepositInsurance`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op8_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleDepositInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let si := fun {i : Nat} (hi : i < metas.length) hnd => slotInfo c metas signers ix df.percProgId hB hi hnd
  let nb := fun {i : Nat} (hi : i < metas.length) hnd => slot_nonLam_bounds c metas signers ix df.percProgId hB hi hnd
  let notD := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hne hndJ hndK n hle {x} h1 h2 => slot_not_in_other_data c metas signers ix df.percProgId hB hj hk hne hndJ hndK n hle (x := x) h1 h2
  let disjT := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hne hndJ hndK x h1 h2 => (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).2.2.1
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, lp, lpTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRR, hRL, hRLT, hRV, ndD, ndM, ndL, ndLT, ndV,
    hLSig, hDLen, hMLen, hMMagPre, hP8Ex, hMktDex, hVpLink, hLTOwnPre, hVpOwnPre, hLTOwnPost, hVpOwnPost, hLTAuth, hSwap, hGenOrRec, hVpCredit⟩ :=
    op8_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD; obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jl, hjl, hLEq, _, hndLFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRL; obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndL := hndLFn ndL; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV; subst hDEq hMEq hLEq hLTEq hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen; have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen
  have hInv0 := hInv; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x → ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt) 253 x → ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x →
      (∀ jr (hjr : jr < metas.length) (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false), accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr = receipt → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat →
        (sPre.readU32 receipt.dataPtr = 0 ∨ LeanSVM.Verify.readPubkey sPre (receipt.dataPtr + InsOff.market) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))) →
        ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x) → sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 h5 => by
    rcases hGenOrRec with hGen | ⟨ndR, hRLen, hRPre, hGenR⟩
    · exact hGen x hLo h1 h2 h3 h4
    · obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR; have hndR := hndRFn ndR
      exact hGenR x hLo h1 h2 (by rw [hREq]; exact h5 jr hjr hndR hREq.symm (slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR (hREq ▸ hRLen)) hRPre) h3 h4
  have hHdrUnch_notTok : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ jlt → j ≠ jv →
      (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧ (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd h1 h2 => by
    have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
      have hb := (nb hj hnd).1 x hx
      refine hFrame5 x hb.1 (if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else notD hj hjd h hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
        (if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else notD hj hjm h hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
        (disjT hj hjlt h1 hnd hndLT x (by omega) (by omega)) (disjT hj hjv h2 hnd hndV x (by omega) (by omega))
        fun jr hjr hndR _ hRSz _ => if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else notD hj hjr h hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
    exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ ∀ jr (hjr : jr < metas.length) (hndR : ((txAccSpecs c metas signers)[jr]'(by rw [txAccSpecs_length]; exact hjr)).isDup = false),
          accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr = receipt → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat →
          (sPre.readU32 receipt.dataPtr = 0 ∨ LeanSVM.Verify.readPubkey sPre (receipt.dataPtr + InsOff.market) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm))) → j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have hI := si hj hnd; have ⟨hNeD, hNeM, hNeR⟩ := hNe j hj hkj
      have hNeLT : j ≠ jlt := fun h => (by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hLTOwnPre))
      have hNeV : j ≠ jv := fun h => (by subst h; exact df.percProgNeSpl ((hI.2.2.2.2.1.trans (by rw [hOr]; exact hOwn)).symm.trans hVpOwnPre))
      refine ⟨(hHdrUnch_notTok j hj hnd hNeLT hNeV).1, (hHdrUnch_notTok j hj hnd hNeLT hNeV).2, fun x hx => ?_⟩; have hb := (nb hj hnd).2 x (by rw [hOr]; exact hx)
      exact hFrame5 x hb.1 (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega)) (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
        (disjT hj hjlt hNeLT hnd hndLT x (by omega) (by omega)) (disjT hj hjv hNeV hnd hndV x (by omega) (by omega)) fun jr hjr hndR hEq hRSz hRP => notD hj hjr (hNeR jr hjr hndR hEq hRSz hRP) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)
    exact ⟨a', hA', hO, hD⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hLT : j ≠ jlt := fun h => (by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hLTOwnPost hOwn)
      have hV : j ≠ jv := fun h => (by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpOwnPost hOwn); have ⟨hO, hL⟩ := hHdrUnch_notTok j hj hnd hLT hV
      exact rewBps_slot_step df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hO hL hMMagPre (fun hJSz x hx hNot352 => by
        have hb := (nb hj hnd).2 x hx
        exact hFrame5 x hb.1 (notD hj hjd (idx_ne_of_sz_ne hJSz hDSz (by decide)) hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
          (if hM : j = jm then hNot352 hM else notD hj hjm hM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega)) (disjT hj hjlt hLT hnd hndLT x (by omega) (by omega))
          (disjT hj hjv hV hnd hndV x (by omega) (by omega)) fun jr hjr hndR _ hRSz _ => notD hj hjr (idx_ne_of_sz_ne hJSz hRSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)) hOwn hSz hMag
  have ⟨hUsrPost, hCapLe⟩ := chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun old hOld => by
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, _, _, _, _, _⟩ := hUsr0; rw [hPAcc] at hOld; cases hOld
    exact hPercUnch pKey old hPAcc hPOwn fun j hj hkj => ⟨idx_ne_of_acct_sz hPAcc hkj hPSz0 hDSz (by decide), idx_ne_of_acct_sz hPAcc hkj hPSz0 hMSz (by decide), fun jr hjr _ _ hRSz _ => idx_ne_of_acct_sz hPAcc hkj hPSz0 hRSz (by decide)⟩
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` (unified post-block for BOTH donate and LP modes)
    obtain ⟨hVpKey, hVSz, hVpNat0, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey hVpNat0; obtain ⟨mint0, tp0, hP8_0⟩ := hP8Ex
    obtain ⟨d2, m2, r2, l2, lt2, mi2, vp2, tp2, ix2, pid2, hP8b, hDWrtM, hVpWrtM, ndT', hMOwnPid, hNdRecOf0⟩ :=
      op8_dex_and_vault_writable hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall; rw [hP8_0] at hP8b; cases hP8b
    have hDNeM := idx_ne_of_sz_ne hDSz hMSz (by decide); have hDNeV := idx_ne_of_sz_ne hDSz hVSz (by decide); have hMNeV := idx_ne_of_sz_ne hMSz hVSz (by decide)
    let vb := fun {i : Nat} (hi : i < metas.length) hnd {sz : UInt64} hsz => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hi hnd (sz := sz) hsz
    let dp := fun {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) hne hndI hndJ {si sj : UInt64} (hsi : _ = si.toNat) (hsj : _ = sj.toNat) =>
      slot_disj_data_pair c metas signers ix df.percProgId hB hi hj hne hndI hndJ (li := si) (lj := sj) (Nat.le_of_eq hsi.symm) (Nat.le_of_eq hsj.symm)
    have hVBD := vb hjd hndD (sz := DexOff.size) (by rw [hDSz]; decide); have hVBM := vb hjm hndM (sz := MktOff.size) (by rw [hMSz]; decide); have hVBV := vb hjv hndV (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz]; decide)
    let sSwap : SvmState := { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }
    have ⟨amt, hSpl', hVb', hFive', hDMag', hDVp', hMeta', hNav8⟩ : ∃ amt : UInt64,
        UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) = UserSecurity.splBalance sSwap (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + amt.toNat ∧
        (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat = (sSwap.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat + amt.toNat ∧
        UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = UserSecurity.dexFiveSum sSwap (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) + amt.toNat ∧
        sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) = sSwap.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) ∧
        UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) = UserSecurity.readPubkey sSwap (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) ∧
        UserSecurity.MktMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) sSwap sPost ∧ UserSecurity.MktInsOp8Nav (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) sSwap sPost := by
      by_cases hDon : (if ixS.len ≥ 10 then sPre.readU8 (ixS.ptr + 9) else 0) ≠ 0
      · have hP8Swap := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 (safeSplCpiHandler df.dexKey df.vaultPdaKey) sPre sPre _ hP8_0
        obtain ⟨amt, ⟨_, hLTSZ⟩, hBodyDon⟩ := op8_donate_spec (safeSplLaw df.dexKey df.vaultPdaKey) hP8Swap hDon hSwapCall
        rw [readU64_with_cpi] at hLTSZ; have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
        exact ⟨amt, hBodyDon hVBD hVBM hVBV (vb hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide))
          (dp hjd hjm hDNeM hndD hndM hDSz hMSz) (dp hjd hjv hDNeV hndD hndV hDSz hVSz) (dp hjd hjlt (idx_ne_of_sz_ne hDSz hLTSz (by decide)) hndD hndLT hDSz hLTSz)
          (dp hjm hjv hMNeV hndM hndV hMSz hVSz) (dp hjm hjlt (idx_ne_of_sz_ne hMSz hLTSz (by decide)) hndM hndLT hMSz hLTSz)⟩
      · have ndR := hNdRecOf0 (Classical.not_not.mp hDon); obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR; have hndR := hndRFn ndR; subst hREq
        obtain ⟨dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid', amt, donate, hP8, _, _, _, _, _, _, _, _, _, _, _, _, _, hRecDon, hTokAcc, hBody⟩ :=
          UserSecurity.compiled_op8_depositInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
        have hEqP8 : Input.parse8 ACC_MEM_LO sPre = .ok (dex', mkt', rec', lp', lt', mint', vp', tp', ix', pid') sPre := by
          have hC := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler sSwap sSwap _ hP8; rwa [with_cpi_default hRes.2.2.1] at hC
        rw [hP8_0] at hEqP8; cases hEqP8; obtain ⟨_, h0', _, _, _, _, _, _, _, _, hRT'⟩ := UserSecurity.parse8_reach hP8_0
        obtain ⟨jt, hjt, hTEq, _, hndTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'; have hndT := hndTFn ndT'; subst hTEq
        have hRSzOf : donate = 0 → (c.acctOrEmpty (metas[jr]'hjr).key).data.size = InsOff.size.toNat := fun hd0 => by
          have hRL := (hRecDon hd0).2.1; rw [readU64_with_cpi] at hRL; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRL
        have hVBT0 := vb hjt hndT (sz := 0) (Nat.zero_le _)
        have ⟨⟨_, hLTSZ⟩, _⟩ := hTokAcc hVBT0 (vb hjv hndV (sz := 0) (Nat.zero_le _)) (vb hjlt hndLT (sz := 0) (Nat.zero_le _)) fun hd0 => let hRSz := hRSzOf hd0
          ⟨vb hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide), slot_hdrDisj_any c metas signers ix df.percProgId hB hjt hjr hndT hndR (Nat.le_of_eq hRSz.symm),
           slot_hdrDisj_any c metas signers ix df.percProgId hB hjv hjr hndV hndR (Nat.le_of_eq hRSz.symm), slot_hdrDisj_any c metas signers ix df.percProgId hB hjlt hjr hndLT hndR (Nat.le_of_eq hRSz.symm)⟩
        rw [readU64_with_cpi] at hLTSZ; have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
        obtain ⟨hSpl', hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, _, _, _, _, _, hNav8⟩ :=
          hBody hVBD hVBM hVBV (vb hjlt hndLT (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSz]; decide)) hVBT0
            (fun hd0 => let hRSz := hRSzOf hd0
              ⟨vb hjr hndR (sz := InsOff.size) (by rw [hRSz]; decide), dp hjr hjd (idx_ne_of_sz_ne hRSz hDSz (by decide)) hndR hndD hRSz hDSz,
               dp hjr hjm (idx_ne_of_sz_ne hRSz hMSz (by decide)) hndR hndM hRSz hMSz, dp hjr hjv (idx_ne_of_sz_ne hRSz hVSz (by decide)) hndR hndV hRSz hVSz,
               dp hjr hjlt (idx_ne_of_sz_ne hRSz hLTSz (by decide)) hndR hndLT hRSz hLTSz, slot_dataDisj_key_any c metas signers ix df.percProgId hB hjr hjt hndR hndT (Nat.le_of_eq hRSz.symm)⟩)
            (dp hjd hjm hDNeM hndD hndM hDSz hMSz) (dp hjd hjv hDNeV hndD hndV hDSz hVSz) (dp hjd hjlt (idx_ne_of_sz_ne hDSz hLTSz (by decide)) hndD hndLT hDSz hLTSz)
            (dp hjm hjv hMNeV hndM hndV hMSz hVSz) (dp hjm hjlt (idx_ne_of_sz_ne hMSz hLTSz (by decide)) hndM hndLT hMSz hLTSz)
        exact ⟨amt, hSpl', hVb', hFive', hDMag', hDVp', hMeta', hNav8⟩
    unfold UserSecurity.MktMetaEq at hMeta'; unfold UserSecurity.MktInsOp8Nav at hNav8
    simp only [sSwap, readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSpl' hVb' hFive' hDMag' hDVp' hMeta' hNav8
    have hDNeLT : jd ≠ jlt := fun h => by
      subst h; obtain ⟨dexA, _, _, hDAcc, _, hDOwn, _, _, _, _, _, _, _, _, _⟩ := hDex0; have hOr : c.acctOrEmpty (metas[jd]'hjd).key = dexA := by unfold Chain.acctOrEmpty; rw [hDexEq, hDAcc]
      exact df.percProgNeSpl (((si hjd hndD).2.2.2.2.1.trans (by rw [hOr]; exact hDOwn)).symm.trans hLTOwnPre)
    have hMNeLT : jm ≠ jlt := fun h => (by subst h; exact df.percProgNeSpl ((hMOwnPid.trans (parseIxOnly_progId_eq c metas signers ix df.percProgId hB h0)).symm.trans hLTOwnPre))
    have hVpMem := (hVpCredit hVpNat0 (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjd hDNeV.symm hndV hndD) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hjv hjm hMNeV.symm hndV hndM) fun hRLen hEq => by
      rw [← hEq, (si hjv hndV).2.2.2.2.2.2.1, hVSz] at hRLen; exact absurd hRLen (by decide)).2
    have hIv := si hjv hndV; rw [hVSz] at hIv; have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) (by omega)
    have h64v : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv).toNat + 88 + 64 := by
      rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
    have ⟨hFivePre, hBackPre⟩ := dex_pre_fiveSum_and_backed df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd hjv hndD hndV hDexEq hVpKey
      (by rw [← hDexEq]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd hndD hDWrtM) (Or.inl (by rw [← hVpKey]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjv hndV hVpWrtM))
      (hHdrUnch_notTok jd hjd hndD hDNeLT hDNeV)
      ⟨fun x hx => by have hb := (nb hjv hndV).1 x (Or.inl hx); exact hVpMem x (by unfold inSpanNat; omega) (fun hin => by unfold inSpan at hin; rw [h64v] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega),
       fun x hx => by have hb := (nb hjv hndV).1 x (Or.inr hx); exact hVpMem x (by unfold inSpanNat; omega) (fun hin => by unfold inSpan at hin; rw [h64v] at hin; have : (8 : UInt64).toNat = 8 := rfl; omega)⟩
      (fun x hx hNot64 => hVpMem x (by unfold inSpanNat at hx ⊢; rw [hPDv] at hx; omega) hNot64) hDMag' hDVp' ⟨by rw [hFive', hVb', hFivePre], by rw [hVb', hSpl']; exact Nat.add_le_add_right hBackPre _⟩
    have ⟨hRecPost, hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hRec0 fun old hOld => by
      obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, hROwner, _⟩ := hRec0; rw [hRAcc] at hOld; cases hOld
      obtain ⟨d3, m3, r3, l3, lt3, mi3, vp3, tp3, ix3, pid3, hP8_3, _, _, _, _, _, hDonOrOwn⟩ := op8_donate_frame_or_owner_signer (safeSplLaw df.dexKey df.vaultPdaKey) hSwapCall
      have hEq3 : Input.parse8 ACC_MEM_LO sPre = .ok (d3, m3, r3, l3, lt3, mi3, vp3, tp3, ix3, pid3) sPre := by
        have hC := (ChainOpFrames.cfs_parse8 (R := fun _ => False) ACC_MEM_LO).1 defaultCpiHandler sSwap sSwap _ hP8_3; rwa [with_cpi_default hRes.2.2.1] at hC
      rw [hP8_0] at hEq3; cases hEq3
      rcases hDonOrOwn with ⟨hDonFr, hTokPair⟩ | hOwnEqFn
      · have hLTSZ := hTokPair.1.2; rw [readU64_with_cpi] at hLTSZ; have hLTSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjlt hndLT hLTSZ
        obtain ⟨rA', hR', hRO, hRD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost rKey old hB hRAcc fun j hj hkj hnd => by
          have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
          have hNeD := idx_ne_of_acct_sz hRAcc hkj hRSz0 hDSz (by decide); have hNeM := idx_ne_of_acct_sz hRAcc hkj hRSz0 hMSz (by decide); have hNeV := idx_ne_of_acct_sz hRAcc hkj hRSz0 hVSz (by decide); have hNeLT := idx_ne_of_acct_sz hRAcc hkj hRSz0 hLTSz (by decide)
          let hn := fun {k : Nat} (hk : k < metas.length) hne hndK {x} hx off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hk hne hnd hndK (x := x) hx off len hfit
          refine ⟨(hHdrUnch_notTok j hj hnd hNeLT hNeV).1, (hHdrUnch_notTok j hj hnd hNeLT hNeV).2, fun x hx => ?_⟩
          have hx' : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hOr]; exact hx
          exact hDonFr ⟨hTokPair.1, hTokPair.2, hVBD⟩ hVBM x ((nb hj hnd).2 x hx').1 (hn hjd hNeD hndD hx' DexOff.vaultBalance 8 (by rw [hDSz]; decide)) (hn hjd hNeD hndD hx' DexOff.totalInsurance 8 (by rw [hDSz]; decide))
            (hn hjm hNeM hndM hx' MktOff.insurance 8 (by rw [hMSz]; decide)) (hn hjlt hNeLT hndLT hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSz]; decide))
            (hn hjv hNeV hndV hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz]; decide)) (hn hjlt hNeLT hndLT hx' 72 57 (by rw [hLTSz]; decide))
        exact ⟨rA', hR', hRO, hRD⟩
      · exact hPercUnch rKey old hRAcc hROwn fun j hj hkj =>
          ⟨idx_ne_of_acct_sz hRAcc hkj hRSz0 hDSz (by decide), idx_ne_of_acct_sz hRAcc hkj hRSz0 hMSz (by decide), fun jr hjr hndR hREq _ _ h => by
            subst h; rw [← hREq] at hOwnEqFn; have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
            have hPreRMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hndR InsOff.magic.toNat (by rw [hOr, hRSz0]; decide)
            rw [hOr, show UInt64.ofNat InsOff.magic.toNat = (0 : UInt64) from rfl, u64_add_0] at hPreRMag
            have hOwnEq := hOwnEqFn (hPreRMag.trans hRMag); simp only [user_readPubkey_with_cpi] at hOwnEq
            exact rec_not_hit_of_owner_sig c metas signers ix df.percProgId hB hNotSig hRAcc hRSz0 hROwner hj hjl hndR hndL hLSig hOwnEq hkj⟩
    have ⟨hMktPost, hNav⟩ :=
      if hHitM : (metas[jm]'hjm).key = mKey then by
        obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, hMShPos⟩ := hMkt0; have hOrM : c.acctOrEmpty (metas[jm]'hjm).key = mA := by unfold Chain.acctOrEmpty; rw [hHitM, hMAcc]
        have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm hndM MktOff.totalInsShares.toNat (by rw [hOrM, hMSz0]; decide)
        rw [hOrM, UInt64.ofNat_toNat] at hPreSh; have ⟨hShLe, hNavM⟩ := hNav8.2 (by rw [hPreSh]; exact hMShPos)
        exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm hHitM hndM (hHdrUnch_notTok jm hjm hndM hMNeLT hMNeV) hMeta' hNav8.1 hNavM (fun _ => Nat.lt_of_lt_of_le (by rw [hPreSh]; exact hMShPos) hShLe)
      else chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hMkt0 fun old hOld => by
        obtain ⟨mA, hMAcc, hMOwn, hMSz0, _, _, _, _, _, _⟩ := hMkt0; rw [hMAcc] at hOld; cases hOld
        exact hPercUnch mKey old hMAcc hMOwn fun j hj hkj => ⟨idx_ne_of_acct_sz hMAcc hkj hMSz0 hDSz (by decide), fun h => by subst h; exact hHitM hkj, fun jr hjr _ _ hRSz _ => idx_ne_of_acct_sz hMAcc hkj hMSz0 hRSz (by decide)⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0; obtain ⟨mA, hMAcc, hMOwn, hMSz0, _, hMDex, _, _, _, _⟩ := hMkt0; obtain ⟨rA, hRAcc, hROwn, hRSz0, hRMag, _, hRMkt⟩ := hRec0
    have hLTNeV : (metas[jlt]'hjlt).key ≠ df.vaultTokKey := fun hEq => by
      have hOrV : c.acctOrEmpty (metas[jlt]'hjlt).key = vA := by unfold Chain.acctOrEmpty; rw [hEq, hVAcc]
      exact foreign_vault_not_user_src df tcb c metas signers ix hVaultNotSig hB hInv0.1 hjlt hjl hndLT hndL hLSig (hLTAuth (by rw [(si hjlt hndLT).2.2.2.2.2.2.1, hOrV, hVInit.2.1]; decide)) hEq
    have hMktNeM := slot_key_ne_of_field_pk c metas signers ix df.percProgId hB MktOff.dex hMAcc hjm hjd hndM hndD (by rw [hMSz0]; decide) hMktDex hMDex hDexEq
    have hDexPost := commitTx_dex_of_unchanged_and_spl_credit df c metas signers ix sPost hB hInv0.1
      (fun old hOld => by rw [hDAcc] at hOld; cases hOld; exact hPercUnch df.dexKey dexA hDAcc hDOwn fun j hj hkj => ⟨fun h => by subst h; exact hDexEq hkj, idx_ne_of_acct_sz hDAcc hkj hDSz0 hMSz (by decide), fun jr hjr _ _ hRSz _ => idx_ne_of_acct_sz hDAcc hkj hDSz0 hRSz (by decide)⟩)
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
        have hNeD := idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hDSz (by decide); have hNeM := idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hMSz (by decide)
        by_cases hEqV : j = jv
        · subst hEqV; have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
          exact hVpCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM) fun hRLen hEq => by
            rw [← hEq, (si hj hnd).2.2.2.2.2.2.1, hOr, hVInit.2.1] at hRLen; exact absurd hRLen (by decide)
        · exact spl_slot_unchanged_of_mem253 c metas signers ix df.percProgId sPost hB hj hnd (by rw [hOr]; exact hVInit.2.1) fun x hx => by
            have hI := si hj hnd; rw [hOr, hVInit.2.1] at hI; unfold inSpanNat at hx
            exact hFrame5 x (by omega) (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega)) (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by rw [hOr, hVInit.2.1]; omega))
              (disjT hj hjlt (fun h => by subst h; exact hLTNeV hkj) hnd hndLT x (by omega) (by rw [hOr, hVInit.2.1]; omega)) (disjT hj hjv hEqV hnd hndV x (by omega) (by rw [hOr, hVInit.2.1]; omega))
              fun jr hjr hndR _ hRSz _ => notD hj hjr (idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hRSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega)
    have ⟨hMktPost, hNav⟩ := chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.2.1 fun old hOld => by
      rw [hMAcc] at hOld; cases hOld; exact hPercUnch mKey mA hMAcc hMOwn fun j hj hkj => ⟨idx_ne_of_acct_sz hMAcc hkj hMSz0 hDSz (by decide), fun h => by subst h; exact hMktNeM hkj, fun jr hjr _ _ hRSz _ => idx_ne_of_acct_sz hMAcc hkj hMSz0 hRSz (by decide)⟩
    have ⟨hRecPost, hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.2.2.1 fun old hOld => by
      rw [hRAcc] at hOld; cases hOld; exact hPercUnch rKey rA hRAcc hROwn fun j hj hkj =>
        ⟨idx_ne_of_acct_sz hRAcc hkj hRSz0 hDSz (by decide), idx_ne_of_acct_sz hRAcc hkj hRSz0 hMSz (by decide), fun jr hjr hndR hREq _ hRPre h => by
          subst h; rw [← hREq] at hRPre
          rcases hRPre with hMag0 | hRM
          · have hOr : c.acctOrEmpty (metas[j]'hj).key = rA := by unfold Chain.acctOrEmpty; rw [hkj, hRAcc]
            have hPreMag := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hndR 0 (by rw [hOr, hRSz0]; decide)
            rw [hOr, show UInt64.ofNat 0 = (0 : UInt64) from rfl, u64_add_0] at hPreMag; exact absurd (hRMag.symm.trans (hPreMag.symm.trans hMag0)) (by decide)
          · exact slot_key_ne_of_field_pk c metas signers ix df.percProgId hB InsOff.market hRAcc hj hjm hndR hndM (by rw [hRSz0]; decide) hRM hRMkt hMktNeM hkj⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

/-! ===========================================================================
    SECTION 2: OP 9 (`WithdrawInsurance`)
    =========================================================================== -/

/-- **Op 9 (`WithdrawInsurance`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op9_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hPosShares : 0 < chainMktTotalInsShares (commitTx c metas signers sPost) mKey)
    (hCall : Program.handleWithdrawInsurance ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  let si := fun {i : Nat} (hi : i < metas.length) hnd => slotInfo c metas signers ix df.percProgId hB hi hnd
  let nb := fun {i : Nat} (hi : i < metas.length) hnd => slot_nonLam_bounds c metas signers ix df.percProgId hB hi hnd
  let notD := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hne hndJ hndK n hle {x} h1 h2 => slot_not_in_other_data c metas signers ix df.percProgId hB hj hk hne hndJ hndK n hle (x := x) h1 h2
  let disjT := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hne hndJ hndK x h1 h2 => (slot_disj_other_nonDup c metas signers ix df.percProgId hB hj hk hne hndJ hndK x h1 h2).2.2.1
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId; have hWf := serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB
  obtain ⟨n, dex, mkt, receipt, destTok, vaultPda, ixS, progPtr, h0, hRD, hRM, hRR, hRDT, hRV, ndD, ndM, ndR, ndDT, ndV,
    hDLen, hMLen, hMMagPre, hRLen, hMktDex, hRecMkt, hVpLink, hSwap, hNoCpiOrCpi⟩ :=
    op9_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hWf hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD; obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jr, hjr, hREq, _, hndRFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRR; obtain ⟨jdt, hjdt, hDTEq, _, hndDTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRDT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndR := hndRFn ndR; have hndDT := hndDTFn ndDT; have hndV := hndVFn ndV; subst hDEq hMEq hREq hDTEq hVEq
  have hDSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd hndD hDLen; have hMSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm hndM hMLen; have hRSz := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr hndR hRLen
  have hInv0 := hInv; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hFrame5 : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x →
      ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧ ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x) → sPost.mem x = sPre.mem x := fun x hLo h1 h2 h3 h4 => by
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hDTO, _, _, _, hCpiFr, _⟩
    · exact hNo x hLo h1 h2 h3
    · have ⟨hNV, hNDT⟩ := h4 hVpO hDTO; exact hCpiFr x hLo h1 h2 h3 hNV hNDT
  have hTokDisjOfPerc : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
      LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId →
      ∀ x, (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
        LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId → LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt)) = splTokenProgId →
        ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv) 253 x ∧ ¬ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jdt) 253 x := fun hj hnd hOwnPre x h1 h2 hVpO hDTO =>
    ⟨disjT hj hjv (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO)) hnd hndV x h1 h2, disjT hj hjdt (fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hDTO)) hnd hndDT x h1 h2⟩
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hHdrJ : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧ (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := by
        have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx => by
          have hb := (nb hj hnd).1 x hx
          have hND := if h : j = jd then by subst h; rw [← hDSz]; exact hb.2.2.2.1 else notD hj hjd h hnd hndD DexOff.size.toNat (by omega) (x := x) (by omega) (by omega)
          have hNM := if h : j = jm then by subst h; intro hin; exact hb.2.2.2.1 (by unfold inSpanNat at hin ⊢; rw [hMSz]; have : MktOff.size.toNat = 416 := rfl; omega) else notD hj hjm h hnd hndM 352 (by rw [hMSz]; decide) (x := x) (by omega) (by omega)
          have hNR := if h : j = jr then by subst h; rw [← hRSz]; exact hb.2.2.2.1 else notD hj hjr h hnd hndR InsOff.size.toNat (by omega) (x := x) (by omega) (by omega)
          rcases hNoCpiOrCpi with hNo | ⟨_, _, hVpP, hDTP, _, hCpiFr, _⟩
          · exact hNo x hb.1 hND hNM hNR
          · exact hCpiFr x hb.1 hND hNM hNR (disjT hj hjv (fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn) hnd hndV x (by omega) (by omega))
              (disjT hj hjdt (fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hDTP hOwn) hnd hndDT x (by omega) (by omega))
        exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hI := si hj hnd; have hOwnPreEq : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by
        unfold readChainAcctFromSlot at hOwn; dsimp only at hOwn
        exact (readPubkey_eq_of_mem_agree (s1 := sPost) (s2 := sPre) (p := AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j))
          (by rw [ownerPtr_toNat (by omega)]; omega) (by rw [ownerPtr_toNat (by omega)]; omega) fun x _ hx => hHdrJ.1 x (by unfold AccountView.ownerPtr at hx; exact hx)).symm.trans hOwn
      exact rewBps_slot_step df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hHdrJ.1 hHdrJ.2 hMMagPre (fun hJSz x hx hNot352 => by
        have hb := (nb hj hnd).2 x hx
        exact hFrame5 x hb.1 (notD hj hjd (idx_ne_of_sz_ne hJSz hDSz (by decide)) hnd hndD DexOff.size.toNat (by omega) (by omega) (by omega))
          (if hM : j = jm then hNot352 hM else notD hj hjm hM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by omega))
          (notD hj hjr (idx_ne_of_sz_ne hJSz hRSz (by decide)) hnd hndR InsOff.size.toNat (by omega) (by omega) (by omega)) (hTokDisjOfPerc hj hnd hOwnPreEq x (by omega) (by omega))) hOwn hSz hMag
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId → (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jr) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe3 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld]
      have ⟨hNeD, hNeM, hNeR⟩ := hNe3 j hj hkj; have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := ((si hj hnd).2.2.2.2.1.trans (by rw [hOr])).trans hOwn
      have hPt := fun x hLo h1 h2 => hFrame5 x hLo (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) h1 h2) (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) h1 h2) (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) h1 h2) (hTokDisjOfPerc hj hnd hOwnPre x h1 h2)
      exact ⟨fun x hx => by have hb := (nb hj hnd).1 x (Or.inl hx); exact hPt x hb.1 (by omega) (by omega), fun x hx => by have hb := (nb hj hnd).1 x (Or.inr hx); exact hPt x hb.1 (by omega) (by omega), fun x hx => by have hb := (nb hj hnd).2 x (by rw [hOr]; exact hx); exact hPt x hb.1 (by omega) (by omega)⟩
    exact ⟨a', hA', hO, hD⟩
  have ⟨hUsrPost, hCapLe⟩ := chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun old hOld => by
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, _, _, _, _, _⟩ := hUsr0; rw [hPAcc] at hOld; cases hOld
    exact hPercUnch pKey old hPAcc hPOwn fun j hj hkj => ⟨idx_ne_of_acct_sz hPAcc hkj hPSz0 hDSz (by decide), idx_ne_of_acct_sz hPAcc hkj hPSz0 hMSz (by decide), idx_ne_of_acct_sz hPAcc hkj hPSz0 hRSz (by decide)⟩
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey`
    obtain ⟨hVpKey, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := si hjd hndD; have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
    obtain ⟨dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid', payout, hP8, hLpSig', _, hDLen', _, _, hMLen', _, _, hRLen', _, _, _, hVpLink', hDTNeVpK, hLpOwn', hTokAcc, hBody⟩ :=
      UserSecurity.compiled_op9_withdrawInsurance_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hEqP8 : Input.parseStrict8 ACC_MEM_LO PErr.aliasedAccounts sPre = .ok (dex', mkt', rec', lp', dt', mint', vp', tp', ix', pid') sPre := by
      have hC := (ChainOpFrames.cfs_parseStrict8 (R := fun _ => False) ACC_MEM_LO PErr.aliasedAccounts).1 defaultCpiHandler { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } _ hP8; rwa [with_cpi_default hRes.2.2.1] at hC
    obtain ⟨d2, m2, r2, l2, dt2, mi2, vp2, tp2, ix2, pid2, hP8b, hDWrtM⟩ := op9_dex_writable hCall; rw [hEqP8] at hP8b; cases hP8b
    obtain ⟨n', h0', hRD', hRM', hRR', hRL', hRDT', _, hRV', hRT'⟩ := UserSecurity.parseStrict8_reach hEqP8; have ⟨ndD', ndM', ndR', ndL', ndDT', _, ndV', ndT'⟩ := parseStrict8_nonDup hEqP8
    obtain ⟨jd', hjd', hDEq', _, hndDFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRD'; obtain ⟨jm', hjm', hMEq', _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRM'
    obtain ⟨jr', hjr', hREq', _, hndRFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRR'; obtain ⟨jl', hjl', hLEq', _, hndLFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRL'
    obtain ⟨jdt', hjdt', hDTEq', _, hndDTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRDT'; obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRV'
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0' hRT'
    have hndD' := hndDFn' ndD'; have hndM' := hndMFn' ndM'; have hndR' := hndRFn' ndR'; have hndL' := hndLFn' ndL'; have hndDT' := hndDTFn' ndDT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'; subst hDEq' hMEq' hREq' hLEq' hDTEq' hVEq' hTEq'
    rw [readU64_with_cpi] at hDLen' hMLen' hRLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hDTNeVpK hLpOwn'
    have hDSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjd' hndD' hDLen'; have hMSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjm' hndM' hMLen'; have hRSz' := slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjr' hndR' hRLen'
    have hDexEq' : (metas[jd']'hjd').key = df.dexKey := by
      have hPtrEq : accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd' := by have hEq0 := h0.symm.trans h0'; injection hEq0 with hTup; exact congrArg (fun t => t.2.1) hTup
      rw [← (si hjd' hndD').2.2.2.1, ← hPtrEq, hId.2.2.2.1]; exact hDexEq
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' (readPubkey_eq_of_user hVpLink')
    have hDNeM := idx_ne_of_sz_ne hDSz' hMSz' (by decide); have hDNeR := idx_ne_of_sz_ne hDSz' hRSz' (by decide); have hMNeR := idx_ne_of_sz_ne hMSz' hRSz' (by decide)
    have hDNeV := idx_ne_of_sz_ne hDSz' hVSz' (by decide); have hMNeV := idx_ne_of_sz_ne hMSz' hVSz' (by decide); have hRNeV := idx_ne_of_sz_ne hRSz' hVSz' (by decide); have hDTNeV : jdt' ≠ jv' := fun h => (by subst h; exact hDTNeVpK rfl)
    let vb := fun {i : Nat} (hi : i < metas.length) hnd {sz : UInt64} hsz => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB hi hnd (sz := sz) hsz
    let hd := fun {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) hndI hndJ {sz : UInt64} (hsz : _ = sz.toNat) => slot_hdrDisj_any c metas signers ix df.percProgId hB hi hj hndI hndJ (sz := sz) (Nat.le_of_eq hsz.symm)
    let dp := fun {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) hne hndI hndJ {si sj : UInt64} (hsi : _ = si.toNat) (hsj : _ = sj.toNat) => slot_disj_data_pair c metas signers ix df.percProgId hB hi hj hne hndI hndJ (li := si) (lj := sj) (Nat.le_of_eq hsi.symm) (Nat.le_of_eq hsj.symm)
    let kd := fun {i j : Nat} (hi : i < metas.length) (hj : j < metas.length) hndI hndJ {sz : UInt64} (hsz : _ = sz.toNat) => slot_keyDisj_any c metas signers ix df.percProgId hB hi hj hndI hndJ (sz := sz) (Nat.le_of_eq hsz.symm)
    let hnHdr := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hndJ hndK {x : UInt64} hx off len hfit => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB hj hk hndJ hndK (x := x) hx off len hfit
    let hnDat := fun {j k : Nat} (hj : j < metas.length) (hk : k < metas.length) hne hndJ hndK {x : UInt64} hx off len hfit => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB hj hk hne hndJ hndK (x := x) hx off len hfit
    have hVBD := vb hjd' hndD' (sz := DexOff.size) (by rw [hDSz']; decide); have hVBM := vb hjm' hndM' (sz := MktOff.size) (by rw [hMSz']; decide); have hVBR := vb hjr' hndR' (sz := InsOff.size) (by rw [hRSz']; decide); have hVBT0 := vb hjt' hndT' (sz := 0) (Nat.zero_le _)
    have hPosOf : payout ≠ 0 → payout > 0 := fun h => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => h (UInt64.toNat_inj.mp hz))
    have hDTSzOf : payout > 0 → (c.acctOrEmpty (metas[jdt']'hjdt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hDTSZ⟩⟩ := hTokAcc hPos hVBD hVBM hVBR hVBT0 (vb hjv' hndV' (sz := 0) (Nat.zero_le _)) (vb hjdt' hndDT' (sz := 0) (Nat.zero_le _))
        (hd hjt' hjd' hndT' hndD' hDSz') (hd hjt' hjm' hndT' hndM' hMSz') (hd hjt' hjr' hndT' hndR' hRSz') (hd hjv' hjd' hndV' hndD' hDSz') (hd hjv' hjm' hndV' hndM' hMSz') (hd hjv' hjr' hndV' hndR' hRSz')
        (hd hjdt' hjd' hndDT' hndD' hDSz') (hd hjdt' hjm' hndDT' hndM' hMSz') (hd hjdt' hjr' hndDT' hndR' hRSz')
      rw [readU64_with_cpi] at hDTSZ; exact slot_size_eq_of_readU64 c metas signers ix df.percProgId hB hjdt' hndDT' hDTSZ
    obtain ⟨hSplIf, _, _, _, hVb', _, _, hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, _, _, _, _, hFrame', hNav9⟩ :=
      hBody hVBD hVBM hVBR hVBT0 (dp hjd' hjm' hDNeM hndD' hndM' hDSz' hMSz') (dp hjd' hjr' hDNeR hndD' hndR' hDSz' hRSz') (dp hjm' hjr' hMNeR hndM' hndR' hMSz' hRSz')
        (kd hjt' hjd' hndT' hndD' hDSz') (kd hjt' hjm' hndT' hndM' hMSz') (kd hjt' hjr' hndT' hndR' hRSz')
        fun hPos => let hDTSz' := hDTSzOf hPos
          ⟨vb hjv' hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide), vb hjdt' hndDT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hDTSz']; decide),
           dp hjd' hjv' hDNeV hndD' hndV' hDSz' hVSz', dp hjd' hjdt' (idx_ne_of_sz_ne hDSz' hDTSz' (by decide)) hndD' hndDT' hDSz' hDTSz',
           dp hjm' hjv' hMNeV hndM' hndV' hMSz' hVSz', dp hjm' hjdt' (idx_ne_of_sz_ne hMSz' hDTSz' (by decide)) hndM' hndDT' hMSz' hDTSz',
           dp hjr' hjv' hRNeV hndR' hndV' hRSz' hVSz', dp hjr' hjdt' (idx_ne_of_sz_ne hRSz' hDTSz' (by decide)) hndR' hndDT' hRSz' hDTSz'⟩
    unfold UserSecurity.MktMetaEq at hMeta'; unfold UserSecurity.MktInsOp9Nav at hNav9
    simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSplIf hVb' hFive' hDMag' hDVp' hMeta' hFrame' hNav9
    have hHdrAll : ∀ (j : Nat) (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false),
        (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧ (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := fun j hj hnd => by
      have hStep : ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → sPost.mem x = sPre.mem x := fun x hx =>
        hFrame' x ((nb hj hnd).1 x hx).1 (hnHdr hj hjd' hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hnHdr hj hjd' hnd hndD' hx DexOff.totalInsurance 8 (by rw [hDSz']; decide))
          (hnHdr hj hjm' hnd hndM' hx MktOff.insurance 8 (by rw [hMSz']; decide)) (hnHdr hj hjm' hnd hndM' hx MktOff.totalInsShares 8 (by rw [hMSz']; decide)) (hnHdr hj hjr' hnd hndR' hx InsOff.shares 8 (by rw [hRSz']; decide))
          (if hp0 : payout = 0 then Or.inl hp0 else Or.inr ⟨hnHdr hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), hnHdr hj hjdt' hnd hndDT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSzOf (hPosOf hp0)]; decide)⟩)
      exact ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
    have hDataUnchA : ∀ {j : Nat} (hj : j < metas.length) (hnd : ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false), j ≠ jd' → j ≠ jm' → j ≠ jr' →
        ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
        (payout > 0 → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧ j ≠ jdt') → sPost.mem x = sPre.mem x := fun hj hnd hNeD hNeM hNeR x hx hTok =>
      hFrame' x ((nb hj hnd).2 x hx).1 (hnDat hj hjd' hNeD hnd hndD' hx DexOff.vaultBalance 8 (by rw [hDSz']; decide)) (hnDat hj hjd' hNeD hnd hndD' hx DexOff.totalInsurance 8 (by rw [hDSz']; decide))
        (hnDat hj hjm' hNeM hnd hndM' hx MktOff.insurance 8 (by rw [hMSz']; decide)) (hnDat hj hjm' hNeM hnd hndM' hx MktOff.totalInsShares 8 (by rw [hMSz']; decide)) (hnDat hj hjr' hNeR hnd hndR' hx InsOff.shares 8 (by rw [hRSz']; decide))
        (if hp0 : payout = 0 then Or.inl hp0 else Or.inr ⟨(hTok (hPosOf hp0)).1, hnDat hj hjdt' (hTok (hPosOf hp0)).2 hnd hndDT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hDTSzOf (hPosOf hp0)]; decide)⟩)
    have hSlotUnchA : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd' ∧ j ≠ jm' ∧ j ≠ jr' ∧ (payout > 0 → j ≠ jv' ∧ j ≠ jdt')) →
        ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hNe => by
      obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = old := by unfold Chain.acctOrEmpty; rw [hkj, hOld];
        have ⟨h1, h2, h3, h4⟩ := hNe j hj hkj
        exact ⟨(hHdrAll j hj hnd).1, (hHdrAll j hj hnd).2, fun x hx =>
          have hx' : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hOr]; exact hx
          hDataUnchA hj hnd h1 h2 h3 x hx' fun hPos => ⟨hnDat hj hjv' (h4 hPos).1 hnd hndV' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), (h4 hPos).2⟩⟩
      exact ⟨a', hA', hO, hD⟩
    have ⟨hFivePre, hBackPre⟩ := dex_pre_fiveSum_and_backed df c metas signers ix hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
    have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd' hjv' hndD' hndV' hDexEq' hVpKey'
      (by rw [← hDexEq']; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd' hndD' hDWrtM) (Or.inr (by rw [hVb']; omega)) (hHdrAll jd' hjd' hndD') (hHdrAll jv' hjv' hndV')
      (fun x hx hNot64 => hDataUnchA hjv' hndV' hDNeV.symm hMNeV.symm hRNeV.symm x (by rw [hVSz']; exact hx) fun _ => ⟨hNot64, hDTNeV.symm⟩) hDMag' hDVp' ⟨by rw [hFive', hVb', hFivePre], by
        by_cases hp0 : payout = 0
        · have hIv := si hjv' hndV'; have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv').toNat + 88 + 64 := by rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
          have hSplEq : UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') = UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
            unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
            exact congrArg UInt64.toNat <| readU64_eq_of_memEqRange (by rw [h64]; omega) fun x hx =>
              hDataUnchA hjv' hndV' hDNeV.symm hMNeV.symm hRNeV.symm x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; rw [hPDv, hVSz']; have : (8 : UInt64).toNat = 8 := rfl; omega) fun hPos => absurd hp0 (by intro h; rw [h] at hPos; exact absurd hPos (by decide))
          rw [hVb', show payout.toNat = 0 from by rw [hp0]; rfl, Nat.sub_zero, hSplEq]; exact hBackPre
        · have ⟨_, hSpl', _⟩ := hSplIf (hPosOf hp0); rw [hVb', hSpl']; omega⟩
    have ⟨hRecPost, hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hRec0 fun old hOld => by
      obtain ⟨rA, hRAcc, _, hRSz0, _, hROwner, _⟩ := hRec0; rw [hRAcc] at hOld; cases hOld
      have hRecNeR := rec_not_hit_of_owner_sig c metas signers ix df.percProgId hB hNotSig hRAcc hRSz0 hROwner hjr' hjl' hndR' hndL' hLpSig' hLpOwn'
      exact hSlotUnchA rKey old hRAcc fun j hj hkj => ⟨idx_ne_of_acct_sz hRAcc hkj hRSz0 hDSz' (by decide), idx_ne_of_acct_sz hRAcc hkj hRSz0 hMSz' (by decide), fun h => by subst h; exact hRecNeR hkj, fun hPos => ⟨idx_ne_of_acct_sz hRAcc hkj hRSz0 hVSz' (by decide), idx_ne_of_acct_sz hRAcc hkj hRSz0 (hDTSzOf hPos) (by decide)⟩⟩
    have ⟨hMktPost, hNav⟩ :=
      if hHitM : (metas[jm']'hjm').key = mKey then by
        obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0
        exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm' hHitM hndM' (hHdrAll jm' hjm' hndM') hMeta' hNav9.1 hNav9.2 fun hWrtM => by
          obtain ⟨mA', hM', _, _, _, _, _, _, hMU64, _⟩ := commitTx_writable_slot_read c metas signers ix df.percProgId sPost mKey mA hB hMAcc jm' hjm' hHitM hndM' hWrtM (hHdrAll jm' hjm' hndM').1 (hHdrAll jm' hjm' hndM').2
          unfold chainMktTotalInsShares Chain.acctOrEmpty at hPosShares; rw [hM', hMU64 MktOff.totalInsShares.toNat (by rw [hMSz0]; decide), UInt64.ofNat_toNat] at hPosShares; exact hPosShares
      else chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hMkt0 fun old hOld => by
        obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0; rw [hMAcc] at hOld; cases hOld
        exact hSlotUnchA mKey old hMAcc fun j hj hkj => ⟨idx_ne_of_acct_sz hMAcc hkj hMSz0 hDSz' (by decide), fun h => by subst h; exact hHitM hkj, idx_ne_of_acct_sz hMAcc hkj hMSz0 hRSz' (by decide), fun hPos => ⟨idx_ne_of_acct_sz hMAcc hkj hMSz0 hVSz' (by decide), idx_ne_of_acct_sz hMAcc hkj hMSz0 (hDTSzOf hPos) (by decide)⟩⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0; obtain ⟨mA, hMAcc, hMOwn, hMSz0, _, hMDex, _, _, _, _⟩ := hMkt0; obtain ⟨rA, hRAcc, hROwn, hRSz0, _, _, hRMkt⟩ := hRec0
    have hMktNeM := slot_key_ne_of_field_pk c metas signers ix df.percProgId hB MktOff.dex hMAcc hjm hjd hndM hndD (by rw [hMSz0]; decide) hMktDex hMDex hDexEq
    have hRecNeR := slot_key_ne_of_field_pk c metas signers ix df.percProgId hB InsOff.market hRAcc hjr hjm hndR hndM (by rw [hRSz0]; decide) hRecMkt hRMkt hMktNeM
    have hDexPost := commitTx_dex_of_unchanged_and_spl_credit df c metas signers ix sPost hB hInv0.1
      (fun old hOld => by rw [hDAcc] at hOld; cases hOld; exact hPercUnch df.dexKey dexA hDAcc hDOwn fun j hj hkj => ⟨fun h => by subst h; exact hDexEq hkj, idx_ne_of_acct_sz hDAcc hkj hDSz0 hMSz (by decide), idx_ne_of_acct_sz hDAcc hkj hDSz0 hRSz (by decide)⟩)
      fun j hj hkj hnd => by
        have hOr : c.acctOrEmpty (metas[j]'hj).key = vA := by unfold Chain.acctOrEmpty; rw [hkj, hVAcc]
        have hNeD := idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hDSz (by decide); have hNeM := idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hMSz (by decide); have hNeR := idx_ne_of_acct_sz hVAcc hkj hVInit.2.1 hRSz (by decide)
        have hUnchSpl : (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat → x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 165 →
            ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size.toNat x → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
            ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jr)) InsOff.size.toNat x → sPost.mem x = sPre.mem x) → _ := fun hStep =>
          spl_slot_unchanged_of_mem253 c metas signers ix df.percProgId sPost hB hj hnd (by rw [hOr]; exact hVInit.2.1) fun x hx => by
            have hI := si hj hnd; rw [hOr, hVInit.2.1] at hI; unfold inSpanNat at hx
            exact hStep x (by omega) (by omega) (by omega) (notD hj hjd hNeD hnd hndD DexOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega)) (notD hj hjm hNeM hnd hndM 352 (by rw [hMSz]; decide) (by omega) (by rw [hOr, hVInit.2.1]; omega)) (notD hj hjr hNeR hnd hndR InsOff.size.toNat (by omega) (by omega) (by rw [hOr, hVInit.2.1]; omega))
        rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hDTCredit⟩
        · exact hUnchSpl fun x hLo _ _ h1 h2 h3 => hNo x hLo h1 h2 h3
        · have hNeV : j ≠ jv := fun h => by subst h; exact foreign_vault_not_pda_src df tcb c metas signers ix hVaultNotSig hB hInv0.1 hjd hjv hndD hndV hDexEq (hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb) hkj
          by_cases hEqDT : j = jdt
          · subst hEqDT; have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
            exact hDTCredit (hNat0.trans hVNat) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjd hNeD hnd hndD) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjm hNeM hnd hndM) (accPtr_ne_of_idx_ne c metas signers ix df.percProgId hB hj hjr hNeR hnd hndR)
          · exact hUnchSpl fun x hLo h1 h2 hD hM hR => hCpiFr x hLo hD hM hR (disjT hj hjv hNeV hnd hndV x h1 (by rw [hOr, hVInit.2.1]; omega)) (disjT hj hjdt hEqDT hnd hndDT x h1 (by rw [hOr, hVInit.2.1]; omega))
    have ⟨hMktPost, hNav⟩ := chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.2.1 fun old hOld => by
      rw [hMAcc] at hOld; cases hOld; exact hPercUnch mKey mA hMAcc hMOwn fun j hj hkj => ⟨idx_ne_of_acct_sz hMAcc hkj hMSz0 hDSz (by decide), fun h => by subst h; exact hMktNeM hkj, idx_ne_of_acct_sz hMAcc hkj hMSz0 hRSz (by decide)⟩
    have ⟨hRecPost, hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.2.2.1 fun old hOld => by
      rw [hRAcc] at hOld; cases hOld; exact hPercUnch rKey rA hRAcc hROwn fun j hj hkj => ⟨idx_ne_of_acct_sz hRAcc hkj hRSz0 hDSz (by decide), idx_ne_of_acct_sz hRAcc hkj hRSz0 hMSz (by decide), fun h => by subst h; exact hRecNeR hkj⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

end Percolator.Verify.ChainTargetSpl2
