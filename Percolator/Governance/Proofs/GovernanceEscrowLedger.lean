import Percolator.Governance.Proofs.GovernanceEscrowBytes

/-!
# Percolator.Governance.Proofs.GovernanceEscrowLedger

Reachable-state escrow ledger solvency over REAL compiled `Percolator.GovernanceModule.dispatch`:
1. Genesis (`InitGovRealm`, Op 0) establishes `RealmEscrowSolvent`.
2. Preservation across EVERY GovernanceModule op (0–10 + unknown) maintains
   `SPL(realm.escrowVault) ≥ Σ live escrow.amount` under off-curve PDA authority.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.DslLedger
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

private theorem escrowGenesis_proved :
    ∀ c pid realm mint vault tok rest sg ix,
      let ms := realm :: mint :: vault :: tok :: rest
      GovTxBounds c ms sg ix → 0 < ix.size → byteArrayRead ix 0 = 0 → govOk c pid ms sg ix = true →
      (c.acctOrEmpty realm.key).lamports ≠ 0 → (c.acctOrEmpty vault.key).lamports ≠ 0 →
      (c.acctOrEmpty vault.key).splIsNative = 0 → (∀ k, escrowContrib pid realm.key k (c.accts k) = 0) →
      RealmEscrowSolvent pid realm.key vault.key (c.acctOrEmpty vault.key).splOwner
        (runGov c pid ms sg ix).accts := by
  intro c pid realm mint vault tok rest sg ix ms hB hPos hOp hOk hRLam hVLam hVNat hZeroEsc
  have F := initRealm_step_facts hB hPos hOp hOk
  obtain ⟨r', hRLk, hRO, hRSz, hRLam', hRMag', hRV'⟩ := F.realmPostLive hRLam
  have hNeVR : vault.key ≠ realm.key := by
    have hNd := hB.2
    simp only [ms, List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
    exact Ne.symm hNd.1.2.1
  cases hOldV : c.accts vault.key with
  | none =>
    exfalso
    simp [Chain.acctOrEmpty, hOldV] at hVLam
  | some vA =>
    have hVLamA : vA.lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hOldV] using hVLam
    have hVLk : (runGov c pid ms sg ix).accts vault.key = some vA :=
      acct_eq_of_frame (F.frame vault.key hNeVR) hOldV hVLamA
    have hEqV : c.acctOrEmpty vault.key = vA := by simp [Chain.acctOrEmpty, hOldV]
    refine ⟨⟨r', hRLk, hRO, hRSz, hRMag', hRV', hRLam'⟩,
      ⟨vA, hVLk, hEqV ▸ F.vaultOwn, hEqV ▸ F.vaultSz, by rw [hEqV],
        hEqV ▸ F.vaultDel0, hEqV ▸ hVNat, hEqV ▸ F.vaultState, hVLamA⟩,
      [], List.nodup_nil, ?_, ?_⟩
    · intro k hNz
      exfalso
      by_cases hkR : k = realm.key
      · subst hkR
        rw [hRLk, escrowContrib_of_magic_ne (realm_magic_ne_escrow hRMag').1] at hNz
        exact hNz rfl
      · have hLe := escrowContrib_le_of_frame (pid := pid) (realm := realm.key) (F.frame k hkR)
        rw [hZeroEsc k] at hLe
        exact hNz (Nat.eq_zero_of_le_zero hLe)
    · unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger sumKeys
      exact Nat.zero_le _

private theorem contrib_zero_of_size165 {pid realm k : Pubkey} {a : ChainAcct} (h : a.data.size = 165) :
    escrowContrib pid realm k (some a) = 0 :=
  escrowContrib_of_size_ne (by rw [h]
                               decide)

private theorem contrib_zero_of_sizeProp {pid realm k : Pubkey} {a : ChainAcct}
    (h : a.data.size = GovProposal.size.toNat) :
    escrowContrib pid realm k (some a) = 0 :=
  escrowContrib_of_size_ne (by rw [h]
                               decide)

private theorem contrib_zero_of_sizeVR {pid realm k : Pubkey} {a : ChainAcct}
    (h : a.data.size = VoteRecord.size.toNat) :
    escrowContrib pid realm k (some a) = 0 :=
  escrowContrib_of_size_ne (by rw [h]
                               decide)

theorem escrowGenesisAndPreservation_proved : EscrowGenesisAndPreservation := by
  refine ⟨escrowGenesis_proved, ?_⟩
  intro c pid realmKey vaultKey escAuth ms sg ix hB hNotSig hNoColl hInv
  cases hOk : govOk c pid ms sg ix with
  | false =>
    rw [govOk_false_accts_eq hOk]
    exact hInv
  | true =>
    by_cases hZero : ix.size = 0
    · exfalso
      have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inl hZero)).1
      rw [hOk] at hRej
      exact Bool.noConfusion hRej
    · have hPos : 0 < ix.size := Nat.pos_of_ne_zero hZero
      have hMin := dispatch_min_accts_core hB hPos hOk
      have hTagLt : (byteArrayRead ix 0).toNat < 11 := by
        by_cases hGe : 11 ≤ (byteArrayRead ix 0).toNat
        · exfalso
          have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inr hGe)).1
          rw [hOk] at hRej
          exact Bool.noConfusion hRej
        · exact Nat.lt_of_not_le hGe
      obtain ⟨⟨rA, hR, hRO, hRSz, hRMag, hRV, hRLam⟩,
        ⟨vA, hV, hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam⟩, ks, hNd, hCov, hSolv⟩ := hInv
      have hInv' : RealmEscrowSolvent pid realmKey vaultKey escAuth c.accts :=
        ⟨⟨rA, hR, hRO, hRSz, hRMag, hRV, hRLam⟩,
          ⟨vA, hV, hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam⟩, ks, hNd, hCov, hSolv⟩
      have hRNotEsc := realm_magic_ne_escrow hRMag
      have hVBalPre : vaultSplBalance c.accts vaultKey = vA.splAmount.toNat := by
        simp [vaultSplBalance, hV]
      rcases tag_cases_lt11 hTagLt with hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp
      · -- Op 0: InitGovRealm
        have hLen := hMin.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := initRealm_step_facts hB hPos hOp hOk
        have hNeR : realmKey ≠ realm.key := by
          intro hEq
          subst hEq
          have hPre0 := F.realmMagicPre
          simp [Chain.acctOrEmpty, hR, hRMag] at hPre0
          exact absurd hPre0 (by decide)
        have hNeV : vaultKey ≠ realm.key := by
          intro hEq
          subst hEq
          have hS := F.realmSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        refine realmEscrowSolvent_of_nonIncreasing hInv'
          ⟨rA, acct_eq_of_frame (F.frame realmKey hNeR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
          ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeV) hV hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        by_cases hk : k = realm.key
        · subst hk
          by_cases hL : (c.acctOrEmpty realm.key).lamports = 0
          · rw [F.realmPostReaped hL, escrowContrib_none]
            exact Nat.zero_le _
          · obtain ⟨r', hLk, _, _, _, hM', _⟩ := F.realmPostLive hL
            rw [hLk, escrowContrib_of_magic_ne (realm_magic_ne_escrow hM').1]
            exact Nat.zero_le _
        · exact escrowContrib_le_of_frame (F.frame k hk)
      · -- Op 1: LockVoteCoins
        have hLen := hMin.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨voter, _ | ⟨voterTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := lock_step_facts hB hPos hOp hOk
        have hNeER : realmKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hNe0 : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ 0 := by
            simpa [Chain.acctOrEmpty, hR] using hRNotEsc.2
          have hEM := (F.existCheck hNe0).1
          have hNotE : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ GOV_ESCROW_MAGIC := by
            simpa [Chain.acctOrEmpty, hR] using hRNotEsc.1
          exact hNotE hEM
        have hNeVTR : realmKey ≠ voterTok.key := by
          intro hEq
          subst hEq
          have hS := F.vtSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeVR : realmKey ≠ vault.key := by
          intro hEq
          subst hEq
          have hS := F.vaultSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeEV : vaultKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hS := F.escSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hNeVTV : vaultKey ≠ voterTok.key := by
          intro hEq
          subst hEq
          rcases F.vtAuth with hOwnE | hDel1
          · have hSO : vA.splOwner = voter.key := by simpa [Chain.acctOrEmpty, hV] using hOwnE
            rw [hVSplO] at hSO
            exact hNotSig (hSO ▸ F.voterSig)
          · have hD : vA.splDelegateOpt = 1 := by simpa [Chain.acctOrEmpty, hV] using hDel1
            rw [hVDel] at hD
            exact absurd hD (by decide)
        have hRealmPost : ∃ r', (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
            sg ix).accts realmKey = some r' ∧ r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 :=
          ⟨rA, acct_eq_of_frame (F.frame realmKey hNeER hNeVTR hNeVR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        have hContribOut : ∀ k, k ≠ escrow.key →
            escrowContrib pid realmKey k
              ((runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix).accts k) ≤
            escrowContrib pid realmKey k (c.accts k) := by
          intro k hNeE
          by_cases hVT : k = voterTok.key
          · subst hVT
            cases hAt : (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
                sg ix).accts voterTok.key with
            | none => exact Nat.zero_le _
            | some vt' =>
              rw [contrib_zero_of_size165 (F.vtPostSome vt' hAt).2]
              exact Nat.zero_le _
          · by_cases hVk : k = vault.key
            · subst hVk
              cases hAt : (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
                  sg ix).accts vault.key with
              | none => exact Nat.zero_le _
              | some v' =>
                rw [contrib_zero_of_size165 (F.vPostSz v' hAt)]
                exact Nat.zero_le _
            · exact escrowContrib_le_of_frame (F.frame k hNeE hVT hVk)
        by_cases hSameR : realm.key = realmKey
        · subst hSameR
          have hSameV : vault.key = vaultKey := by
            have hRV' := F.realmVault
            simpa [Chain.acctOrEmpty, hR, hRV] using hRV'.symm
          have hVLam' : (c.acctOrEmpty vault.key).lamports ≠ 0 := by
            rw [hSameV]
            simpa [Chain.acctOrEmpty, hV] using hVLam
          obtain ⟨v', hVLk', hVO', hVSz', hVAmt', hVSplO', hVDel', hVNat', hVSt', hVLam''⟩ := F.vPostLive hVLam'
          have hEqV : c.acctOrEmpty vault.key = vA := by simp [hSameV, Chain.acctOrEmpty, hV]
          have hNoOv : vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := hEqV ▸ F.vNoOverflow
          have hVAmtNat : v'.splAmount.toNat = vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat := by
            rw [hVAmt', hEqV, UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]
          have hEscDelta : escrowContrib pid realm.key escrow.key
              ((runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
                sg ix).accts escrow.key) ≤
              escrowContrib pid realm.key escrow.key (c.accts escrow.key) + (byteArrayReadU64 ix 1).toNat := by
            by_cases hEL : (c.acctOrEmpty escrow.key).lamports = 0
            · rw [F.escPostReaped hEL, escrowContrib_none]
              exact Nat.zero_le _
            · obtain ⟨e', hELk, hEO', hESz', _, hEM', hER', _, _, hEA'⟩ := F.escPostLive hEL
              rw [hELk, escrowContrib_eq_amount hEO' hESz' hEM' hER', hEA']
              cases hOldE : c.accts escrow.key with
              | none =>
                exfalso
                simp [Chain.acctOrEmpty, hOldE] at hEL
              | some eA =>
                have hEqE : c.acctOrEmpty escrow.key = eA := by simp [Chain.acctOrEmpty, hOldE]
                by_cases hM0 : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic = 0
                · simp only [hM0, ↓reduceIte]
                  omega
                · simp only [hM0, ↓reduceIte]
                  obtain ⟨hME, hRE, _⟩ := F.existCheck hM0
                  rw [escrowContrib_eq_amount (hEqE ▸ F.escOwn) (hEqE ▸ F.escSz) (hEqE ▸ hME) (hEqE ▸ hRE)]
                  rw [hEqE]
                  exact Nat.le_refl _
          let accts' :=
            (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest) sg ix).accts
          by_cases hIn : escrow.key ∈ ks
          · refine ⟨hRealmPost,
              ⟨v', hSameV ▸ hVLk', hVO', hVSz', hVSplO'.trans (hEqV ▸ hVSplO),
                hVDel'.trans (hEqV ▸ hVDel), hVNat'.trans (hEqV ▸ hVNat), hVSt', hVLam''⟩,
              ks, hNd, ?_, ?_⟩
            · intro k hNz
              by_cases hk : k = escrow.key
              · exact hk ▸ hIn
              · exact hCov k (fun h0 => hNz (Nat.eq_zero_of_le_zero (h0 ▸ hContribOut k hk)))
            · unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger at hSolv ⊢
              dsimp only at hSolv ⊢
              rw [hVBalPre] at hSolv
              have hVB' : vaultSplBalance accts' vaultKey = v'.splAmount.toNat := by
                simp [vaultSplBalance, accts', hSameV ▸ hVLk']
              change sumKeys (escrowContrib pid realm.key) ks accts' ≤ vaultSplBalance accts' vaultKey
              rw [hVB', hVAmtNat]
              have hSum := sumKeys_add_at (escrowContrib pid realm.key) ks hNd accts' c.accts
                escrow.key (byteArrayReadU64 ix 1).toNat hEscDelta (fun k _ hNe => hContribOut k hNe)
              omega
          · have hNd' : (escrow.key :: ks).Nodup := List.nodup_cons.mpr ⟨hIn, hNd⟩
            have hPreE0 : escrowContrib pid realm.key escrow.key (c.accts escrow.key) = 0 :=
              Classical.byContradiction fun hNz => hIn (hCov escrow.key hNz)
            refine ⟨hRealmPost,
              ⟨v', hSameV ▸ hVLk', hVO', hVSz', hVSplO'.trans (hEqV ▸ hVSplO),
                hVDel'.trans (hEqV ▸ hVDel), hVNat'.trans (hEqV ▸ hVNat), hVSt', hVLam''⟩,
              escrow.key :: ks, hNd', ?_, ?_⟩
            · intro k hNz
              by_cases hk : k = escrow.key
              · exact hk ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hCov k (fun h0 => hNz (Nat.eq_zero_of_le_zero (h0 ▸ hContribOut k hk))))
            · unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger at hSolv ⊢
              dsimp only at hSolv ⊢
              rw [hVBalPre] at hSolv
              have hVB' : vaultSplBalance accts' vaultKey = v'.splAmount.toNat := by
                simp [vaultSplBalance, accts', hSameV ▸ hVLk']
              change escrowContrib pid realm.key escrow.key (accts' escrow.key) +
                sumKeys (escrowContrib pid realm.key) ks accts' ≤ vaultSplBalance accts' vaultKey
              rw [hVB', hVAmtNat]
              have hRest := sumKeys_le_of_pointwise (escrowContrib pid realm.key) ks accts' c.accts
                (fun k hk => hContribOut k (fun hEq => hIn (hEq ▸ hk)))
              change escrowContrib pid realm.key escrow.key (accts' escrow.key) ≤
                escrowContrib pid realm.key escrow.key (c.accts escrow.key) + (byteArrayReadU64 ix 1).toNat at hEscDelta
              omega
        · -- Different realm: escrow post-contrib for realmKey is 0, vaultKey either untouched or credited
          have hVaultPost : ∃ v', (runGov c pid (realm :: escrow :: voter :: voterTok :: mint :: vault :: tok :: rest)
              sg ix).accts vaultKey = some v' ∧ v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
              v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧ v'.splIsNative = 0 ∧ v'.splState = 1 ∧
              v'.lamports ≠ 0 ∧ vaultSplBalance c.accts vaultKey ≤ v'.splAmount.toNat := by
            by_cases hSameV : vaultKey = vault.key
            · subst hSameV
              have hVLam' : (c.acctOrEmpty vault.key).lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hV] using hVLam
              obtain ⟨v', hVLk', hVO', hVSz', hVAmt', hVSplO', hVDel', hVNat', hVSt', hVLam''⟩ := F.vPostLive hVLam'
              have hEqV : c.acctOrEmpty vault.key = vA := by simp [Chain.acctOrEmpty, hV]
              have hNoOv : vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := hEqV ▸ F.vNoOverflow
              have hVAmtNat : v'.splAmount.toNat = vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat := by
                rw [hVAmt', hEqV, UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]
              have hGe : vaultSplBalance c.accts vault.key ≤ v'.splAmount.toNat := by
                rw [hVBalPre, hVAmtNat]
                omega
              exact ⟨v', hVLk', hVO', hVSz', hVSplO'.trans (hEqV ▸ hVSplO),
                hVDel'.trans (hEqV ▸ hVDel), hVNat'.trans (hEqV ▸ hVNat), hVSt', hVLam'', hGe⟩
            · exact ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeEV hNeVTV hSameV) hV hVLam,
                hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost hVaultPost (fun k => ?_)
          by_cases hk : k = escrow.key
          · subst hk
            by_cases hEL : (c.acctOrEmpty escrow.key).lamports = 0
            · rw [F.escPostReaped hEL, escrowContrib_none]
              exact Nat.zero_le _
            · obtain ⟨e', hELk, _, _, _, _, hER', _, _, _⟩ := F.escPostLive hEL
              have hNeRm : (VoteEscrow.readBytes e'.data).realm ≠ realmKey := by
                rw [hER']
                exact hSameR
              rw [hELk, escrowContrib_of_realm_ne hNeRm]
              exact Nat.zero_le _
          · exact hContribOut k hk
      · -- Op 2: UnlockVoteCoins
        have hLen := hMin.2.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨owner,
          _ | ⟨ownerTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨escAuthM, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := unlock_step_facts hB hPos hOp hOk
        have hNeER : realmKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hEM := F.escMagic
          have hNotE : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ GOV_ESCROW_MAGIC := by
            simpa [Chain.acctOrEmpty, hR] using hRNotEsc.1
          exact hNotE hEM
        have hNeVR : realmKey ≠ vault.key := by
          intro hEq
          subst hEq
          have hS := F.vaultSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeOTR : realmKey ≠ ownerTok.key := by
          intro hEq
          subst hEq
          have hS := F.otSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeEV : vaultKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hS := F.escSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hRealmPost : ∃ r',
            (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
              sg ix).accts realmKey = some r' ∧ r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 :=
          ⟨rA, acct_eq_of_frame (F.frame realmKey hNeER hNeVR hNeOTR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        have hContribOut : ∀ k, k ≠ escrow.key →
            escrowContrib pid realmKey k
              ((runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
                sg ix).accts k) ≤
            escrowContrib pid realmKey k (c.accts k) := by
          intro k hNeE
          by_cases hVk : k = vault.key
          · subst hVk
            cases hAt : (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
                sg ix).accts vault.key with
            | none => exact Nat.zero_le _
            | some v' =>
              rw [contrib_zero_of_size165 (F.vaultPostSz v' hAt)]
              exact Nat.zero_le _
          · by_cases hOT : k = ownerTok.key
            · subst hOT
              cases hAt :
                  (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
                    sg ix).accts ownerTok.key with
              | none => exact Nat.zero_le _
              | some t' =>
                rw [contrib_zero_of_size165 (F.otPostSz t' hAt)]
                exact Nat.zero_le _
            · exact escrowContrib_le_of_frame (F.frame k hNeE hVk hOT)
        by_cases hSameR : realm.key = realmKey
        · subst hSameR
          have hSameV : vault.key = vaultKey := by
            have hRV' := F.realmVault
            simpa [Chain.acctOrEmpty, hR, hRV] using hRV'.symm
          have hEqV : c.acctOrEmpty vault.key = vA := by simp [hSameV, Chain.acctOrEmpty, hV]
          obtain ⟨v', hVLk', hVO', hVSz', hVAmt', hVSplO', hVDel', hVNat', hVSt', hVLam''⟩ :=
            F.vaultPostLive (hEqV ▸ hVNat) (hEqV ▸ hVLam)
          have hDebit : (byteArrayReadU64 ix 1).toNat ≤ vA.splAmount.toNat := hEqV ▸ F.vaultDebit
          have hVAmtNat : v'.splAmount.toNat = vA.splAmount.toNat - (byteArrayReadU64 ix 1).toNat := by
            rw [hVAmt', hEqV, u64_sub_toNat_noWrap hDebit]
          cases hOldE : c.accts escrow.key with
          | none =>
            exfalso
            have hS := F.escSz
            simp [Chain.acctOrEmpty, hOldE] at hS
            exact absurd hS (by decide)
          | some eA =>
            have hEqE : c.acctOrEmpty escrow.key = eA := by simp [Chain.acctOrEmpty, hOldE]
            have hPreE : escrowContrib pid realm.key escrow.key (c.accts escrow.key) =
                (VoteEscrow.readBytes eA.data).amount.toNat := by
              rw [hOldE]
              exact escrowContrib_eq_amount (hEqE ▸ F.escOwn) (hEqE ▸ F.escSz)
                (hEqE ▸ F.escMagic) (hEqE ▸ F.escRealm)
            have hAmtPosNat : 0 < (byteArrayReadU64 ix 1).toNat := UInt64.lt_iff_toNat_lt.mp F.amtPos
            have hEscLeNat : (byteArrayReadU64 ix 1).toNat ≤ (VoteEscrow.readBytes eA.data).amount.toNat :=
              hEqE ▸ F.escLe
            have hInKs : escrow.key ∈ ks := hCov escrow.key (by
              rw [hPreE]
              omega)
            let accts' :=
              (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
                sg ix).accts
            have hEscDrop : escrowContrib pid realm.key escrow.key (accts' escrow.key) +
                (byteArrayReadU64 ix 1).toNat ≤ escrowContrib pid realm.key escrow.key (c.accts escrow.key) := by
              rw [hPreE]
              by_cases hEL : (c.acctOrEmpty escrow.key).lamports = 0
              · rw [show accts' escrow.key = none from F.escPostReaped hEL, escrowContrib_none]
                omega
              · obtain ⟨e', hELk, hEO', hESz', _, hEM', hER', _, _, hEA'⟩ := F.escPostLive hEL
                rw [show accts' escrow.key = some e' from hELk,
                  escrowContrib_eq_amount hEO' hESz' hEM' hER', hEA', hEqE, u64_sub_toNat_noWrap hEscLeNat]
                omega
            refine ⟨hRealmPost,
              ⟨v', hSameV ▸ hVLk', hVO', hVSz', hVSplO'.trans (hEqV ▸ hVSplO),
                hVDel' (hEqV ▸ hVDel), hVNat', hVSt', hVLam''⟩,
              ks, hNd, ?_, ?_⟩
            · intro k hNz
              by_cases hk : k = escrow.key
              · exact hk ▸ hInKs
              · exact hCov k (fun h0 => hNz (Nat.eq_zero_of_le_zero (h0 ▸ hContribOut k hk)))
            · unfold LedgerSpec.Solvent KeyedLedger.total escrowLedger at hSolv ⊢
              dsimp only at hSolv ⊢
              rw [hVBalPre] at hSolv
              have hVB' : vaultSplBalance accts' vaultKey = v'.splAmount.toNat := by
                simp [vaultSplBalance, accts', hSameV ▸ hVLk']
              change sumKeys (escrowContrib pid realm.key) ks accts' ≤ vaultSplBalance accts' vaultKey
              rw [hVB', hVAmtNat]
              have hSum := sumKeys_sub_at (escrowContrib pid realm.key) ks hNd accts' c.accts
                escrow.key (byteArrayReadU64 ix 1).toNat hInKs hEscDrop (fun k _ hNe => hContribOut k hNe)
              omega
        · -- Different realm: PDA collision-freeness proves vaultKey ≠ vault.key
          have hNeVV : vaultKey ≠ vault.key := by
            intro hEq
            have hEqV : c.acctOrEmpty vault.key = vA := by simp [← hEq, Chain.acctOrEmpty, hV]
            have hAuthEq : escAuthM.key = escAuth := by
              rcases F.vaultAuth with hSO | hD1
              · rw [hEqV, hVSplO] at hSO
                exact hSO.symm
              · rw [hEqV, hVDel] at hD1
                exact absurd hD1 (by decide)
            have hNotSigM : escAuthM.key ∉ sg := hAuthEq ▸ hNotSig
            have hDer := F.pdaCheck hNotSigM
            rw [hAuthEq] at hDer
            exact hNoColl realm List.mem_cons_self hSameR F.realmOwn F.realmSz F.realmMagic
              (GovRealm.readBytes (c.acctOrEmpty realm.key).data).escAuthBump hDer
          have hVaultPost : ∃ v',
              (runGov c pid (realm :: escrow :: owner :: ownerTok :: mint :: vault :: escAuthM :: tok :: rest)
                sg ix).accts vaultKey = some v' ∧ v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧
              v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧ v'.splIsNative = 0 ∧ v'.splState = 1 ∧
              v'.lamports ≠ 0 ∧ vaultSplBalance c.accts vaultKey ≤ v'.splAmount.toNat := by
            by_cases hOT : vaultKey = ownerTok.key
            · subst hOT
              have hVLam' : (c.acctOrEmpty ownerTok.key).lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hV] using hVLam
              obtain ⟨t', hTLk', hTO', hTSz', hTAmt', hTSplO', hTDel', hTNat', hTSt', hTLam''⟩ := F.otPostLive hVLam'
              have hEqV : c.acctOrEmpty ownerTok.key = vA := by simp [Chain.acctOrEmpty, hV]
              have hNoOv : vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := hEqV ▸ F.otNoOverflow
              have hTAmtNat : t'.splAmount.toNat = vA.splAmount.toNat + (byteArrayReadU64 ix 1).toNat := by
                rw [hTAmt', hEqV, UInt64.toNat_add, Nat.mod_eq_of_lt hNoOv]
              have hGe : vaultSplBalance c.accts ownerTok.key ≤ t'.splAmount.toNat := by
                rw [hVBalPre, hTAmtNat]
                omega
              exact ⟨t', hTLk', hTO', hTSz', hTSplO'.trans (hEqV ▸ hVSplO),
                hTDel'.trans (hEqV ▸ hVDel), hTNat'.trans (hEqV ▸ hVNat), hTSt', hTLam'', hGe⟩
            · exact ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeEV hNeVV hOT) hV hVLam,
                hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost hVaultPost (fun k => ?_)
          by_cases hk : k = escrow.key
          · subst hk
            by_cases hEL : (c.acctOrEmpty escrow.key).lamports = 0
            · rw [F.escPostReaped hEL, escrowContrib_none]
              exact Nat.zero_le _
            · obtain ⟨e', hELk, _, _, _, _, hER', _, _, _⟩ := F.escPostLive hEL
              have hNeRm : (VoteEscrow.readBytes e'.data).realm ≠ realmKey := by
                rw [hER']
                exact hSameR
              rw [hELk, escrowContrib_of_realm_ne hNeRm]
              exact Nat.zero_le _
          · exact hContribOut k hk
      · -- Op 3: CreateProposal
        have hLen := hMin.2.2.2.1 hOp
        rcases ms with _ | ⟨realm, _ | ⟨prop, _ | ⟨mint, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := createProposal_step_facts hB hPos hOp hOk
        have hNePR : realmKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeRV : vaultKey ≠ realm.key := by
          intro hEq
          subst hEq
          have hS := F.realmSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hNePV : vaultKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hRealmPost : ∃ r', (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts realmKey = some r' ∧
            r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 := by
          by_cases hRR : realmKey = realm.key
          · subst hRR
            obtain ⟨r', hLk, hO', hSz', hL', hM', hV'⟩ := F.realmPostLive (by simpa [Chain.acctOrEmpty, hR] using hRLam)
            have hEqR : c.acctOrEmpty realm.key = rA := by simp [Chain.acctOrEmpty, hR]
            exact ⟨r', hLk, hO', hSz', hM', hV'.trans (hEqR ▸ hRV), hL'⟩
          · exact ⟨rA, acct_eq_of_frame (F.frame realmKey hRR hNePR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost
          ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeRV hNePV) hV hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        by_cases hkR : k = realm.key
        · subst hkR
          by_cases hL : (c.acctOrEmpty realm.key).lamports = 0
          · rw [F.realmPostReaped hL, escrowContrib_none]
            exact Nat.zero_le _
          · obtain ⟨r', hLk, _, _, _, hM', _⟩ := F.realmPostLive hL
            rw [hLk, escrowContrib_of_magic_ne (realm_magic_ne_escrow hM').1]
            exact Nat.zero_le _
        · by_cases hkP : k = prop.key
          · subst hkP
            cases hAt : (runGov c pid (realm :: prop :: mint :: rest) sg ix).accts prop.key with
            | none => exact Nat.zero_le _
            | some p' =>
              rw [contrib_zero_of_sizeProp (F.propPostSz p' hAt)]
              exact Nat.zero_le _
          · exact escrowContrib_le_of_frame (F.frame k hkR hkP)
      · -- Op 4: CastVote
        have hLen := hMin.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨escrow, _ | ⟨voteRec, _ | ⟨voter, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := castVote_step_facts hB hPos hOp hOk
        have hNePR : realmKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeER : realmKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hEM := F.escMagic
          have hNotE : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ GOV_ESCROW_MAGIC := by
            simpa [Chain.acctOrEmpty, hR] using hRNotEsc.1
          exact hNotE hEM
        have hNeVR : realmKey ≠ voteRec.key := by
          intro hEq
          subst hEq
          have hS := F.vrSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNePV : vaultKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hNeEV : vaultKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hS := F.escSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hNeVV : vaultKey ≠ voteRec.key := by
          intro hEq
          subst hEq
          have hS := F.vrSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        refine realmEscrowSolvent_of_nonIncreasing hInv'
          ⟨rA, acct_eq_of_frame (F.frame realmKey hNePR hNeER hNeVR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
          ⟨vA, acct_eq_of_frame (F.frame vaultKey hNePV hNeEV hNeVV) hV hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        by_cases hkP : k = prop.key
        · subst hkP
          cases hAt : (runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix).accts prop.key with
          | none => exact Nat.zero_le _
          | some p' =>
            rw [contrib_zero_of_sizeProp (F.propPostSz p' hAt)]
            exact Nat.zero_le _
        · by_cases hkE : k = escrow.key
          · subst hkE
            by_cases hEL : (c.acctOrEmpty escrow.key).lamports = 0
            · rw [F.escPostReaped hEL, escrowContrib_none]
              exact Nat.zero_le _
            · obtain ⟨e', hELk, hEO', hESz', _, hEM', hER', _, hEA', _⟩ := F.escPostLive hEL
              cases hOldE : c.accts escrow.key with
              | none =>
                exfalso
                simp [Chain.acctOrEmpty, hOldE] at hEL
              | some eA =>
                have hEqE : c.acctOrEmpty escrow.key = eA := by simp [Chain.acctOrEmpty, hOldE]
                by_cases hERm : (VoteEscrow.readBytes eA.data).realm = realmKey
                · rw [hELk, escrowContrib_eq_amount hEO' hESz' hEM' (hER'.trans (hEqE ▸ hERm)),
                    hEA', hEqE, escrowContrib_eq_amount (hEqE ▸ F.escOwn) (hEqE ▸ F.escSz) (hEqE ▸ F.escMagic) hERm]
                  exact Nat.le_refl _
                · have hNeRm : (VoteEscrow.readBytes e'.data).realm ≠ realmKey := by
                    rw [hER', hEqE]
                    exact hERm
                  rw [hELk, escrowContrib_of_realm_ne hNeRm]
                  exact Nat.zero_le _
          · by_cases hkV : k = voteRec.key
            · subst hkV
              cases hAt : (runGov c pid (prop :: escrow :: voteRec :: voter :: rest) sg ix).accts voteRec.key with
              | none => exact Nat.zero_le _
              | some vr' =>
                rw [contrib_zero_of_sizeVR (F.vrPostSz vr' hAt)]
                exact Nat.zero_le _
            · exact escrowContrib_le_of_frame (F.frame k hkP hkE hkV)
      · -- Op 5: FinalizeProposal
        have hLen := hMin.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have hFin := finalizeProposalIff_proved c pid prop realm mint rest sg ix hB hPos hOp
        have hG := hFin.1.mp hOk
        have hFr := finalize_step_frame hB hPos hOp hOk
        have hNePR : realmKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.1
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNePV : vaultKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.1
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        refine realmEscrowSolvent_of_nonIncreasing hInv'
          ⟨rA, acct_eq_of_frame (hFr.2 realmKey hNePR) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
          ⟨vA, acct_eq_of_frame (hFr.2 vaultKey hNePV) hV hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        by_cases hkP : k = prop.key
        · subst hkP
          cases hAt : (runGov c pid (prop :: realm :: mint :: rest) sg ix).accts prop.key with
          | none => exact Nat.zero_le _
          | some p' =>
            rw [contrib_zero_of_sizeProp (hFr.1 p' hAt)]
            exact Nat.zero_le _
        · exact escrowContrib_le_of_frame (hFr.2 k hkP)
      · -- Op 6: AllocVoteRecord
        have hLen := hMin.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨payer, _ | ⟨voteRec, _ | ⟨sysProg, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := allocVoteRecord_step_facts hB hPos hOp hOk
        have hRSzNz : rA.data.size ≠ 0 := by
          rw [hRSz]
          decide
        have hVSzNz : vA.data.size ≠ 0 := by
          rw [hVSz]
          decide
        refine realmEscrowSolvent_of_nonIncreasing hInv'
          ⟨rA, F.preservesNonZeroData realmKey rA hR hRSzNz hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
          ⟨vA, F.preservesNonZeroData vaultKey vA hV hVSzNz hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        cases hAt : (runGov c pid (payer :: voteRec :: sysProg :: rest) sg ix).accts k with
        | none => exact Nat.zero_le _
        | some a' =>
          by_cases hkV : k = voteRec.key
          · subst hkV
            rw [escrowContrib_of_size_ne (F.voteRecPostNotEscrow a' hAt)]
            exact Nat.zero_le _
          · by_cases hkP : k = payer.key
            · subst hkP
              by_cases hSzE : a'.data.size = VoteEscrow.size.toNat
              · rw [F.payerPostNotNewEscrow a' hAt hSzE]
                exact Nat.le_refl _
              · rw [escrowContrib_of_size_ne hSzE]
                exact Nat.zero_le _
            · rw [F.otherPostNotNewEscrow k a' hkP hkV hAt]
              exact Nat.le_refl _
      · -- Op 7: CloseVoteEscrow
        have hLen := hMin.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨escrow, _ | ⟨owner, _ | ⟨dest, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeEscrow_step_facts hB hPos hOp hOk
        have hNeER : realmKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hEM := F.escMagic
          have hNotE : (VoteEscrow.readBytes (c.acctOrEmpty escrow.key).data).magic ≠ GOV_ESCROW_MAGIC := by
            simpa [Chain.acctOrEmpty, hR] using hRNotEsc.1
          exact hNotE hEM
        have hNeEV : vaultKey ≠ escrow.key := by
          intro hEq
          subst hEq
          have hS := F.escSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hRealmPost : ∃ r', (runGov c pid (escrow :: owner :: dest :: rest) sg ix).accts realmKey = some r' ∧
            r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 := by
          by_cases hD : realmKey = dest.key
          · subst hD
            obtain ⟨r', hLk, hO', hDat', hL'⟩ := F.destPostLive rA hR hRLam
            exact ⟨r', hLk, hO'.trans hRO, hDat' ▸ hRSz, hDat' ▸ hRMag, hDat' ▸ hRV, hL'⟩
          · exact ⟨rA, acct_eq_of_frame (F.frame realmKey hNeER hD) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        have hVaultPost : ∃ v', (runGov c pid (escrow :: owner :: dest :: rest) sg ix).accts vaultKey = some v' ∧
            v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧ v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧
            v'.splIsNative = 0 ∧ v'.splState = 1 ∧ v'.lamports ≠ 0 ∧
            vaultSplBalance c.accts vaultKey ≤ v'.splAmount.toNat := by
          by_cases hD : vaultKey = dest.key
          · subst hD
            obtain ⟨v', hLk, hO', hDat', hL'⟩ := F.destPostLive vA hV hVLam
            exact ⟨v', hLk, hO'.trans hVO, hDat' ▸ hVSz,
              by simpa [ChainAcct.splOwner, hDat'] using hVSplO,
              by simpa [ChainAcct.splDelegateOpt, hDat'] using hVDel,
              by simpa [ChainAcct.splIsNative, hDat'] using hVNat,
              by simpa [ChainAcct.splState, hDat'] using hVSt,
              hL', by simp [ChainAcct.splAmount, hDat', hVBalPre]⟩
          · exact ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeEV hD) hV hVLam,
              hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
        refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost hVaultPost (fun k => ?_)
        by_cases hkE : k = escrow.key
        · subst hkE
          rw [F.escPostNone, escrowContrib_none]
          exact Nat.zero_le _
        · by_cases hkD : k = dest.key
          · subst hkD
            exact escrowContrib_le_of_dest F.destPostData
          · exact escrowContrib_le_of_frame (F.frame k hkE hkD)
      · -- Op 8: CloseVoteRecord
        have hLen := hMin.2.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨voteRec, _ | ⟨prop, _ | ⟨voter, _ | ⟨dest, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeVoteRec_step_facts hB hPos hOp hOk
        have hNeVR : realmKey ≠ voteRec.key := by
          intro hEq
          subst hEq
          have hS := F.vrSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNeVV : vaultKey ≠ voteRec.key := by
          intro hEq
          subst hEq
          have hS := F.vrSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hRealmPost : ∃ r',
            (runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix).accts realmKey = some r' ∧
            r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 := by
          by_cases hD : realmKey = dest.key
          · subst hD
            obtain ⟨r', hLk, hO', hDat', hL'⟩ := F.destPostLive rA hR hRLam
            exact ⟨r', hLk, hO'.trans hRO, hDat' ▸ hRSz, hDat' ▸ hRMag, hDat' ▸ hRV, hL'⟩
          · exact ⟨rA, acct_eq_of_frame (F.frame realmKey hNeVR hD) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        have hVaultPost : ∃ v',
            (runGov c pid (voteRec :: prop :: voter :: dest :: rest) sg ix).accts vaultKey = some v' ∧
            v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧ v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧
            v'.splIsNative = 0 ∧ v'.splState = 1 ∧ v'.lamports ≠ 0 ∧
            vaultSplBalance c.accts vaultKey ≤ v'.splAmount.toNat := by
          by_cases hD : vaultKey = dest.key
          · subst hD
            obtain ⟨v', hLk, hO', hDat', hL'⟩ := F.destPostLive vA hV hVLam
            exact ⟨v', hLk, hO'.trans hVO, hDat' ▸ hVSz,
              by simpa [ChainAcct.splOwner, hDat'] using hVSplO,
              by simpa [ChainAcct.splDelegateOpt, hDat'] using hVDel,
              by simpa [ChainAcct.splIsNative, hDat'] using hVNat,
              by simpa [ChainAcct.splState, hDat'] using hVSt,
              hL', by simp [ChainAcct.splAmount, hDat', hVBalPre]⟩
          · exact ⟨vA, acct_eq_of_frame (F.frame vaultKey hNeVV hD) hV hVLam,
              hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
        refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost hVaultPost (fun k => ?_)
        by_cases hkV : k = voteRec.key
        · subst hkV
          rw [F.vrPostNone, escrowContrib_none]
          exact Nat.zero_le _
        · by_cases hkD : k = dest.key
          · subst hkD
            exact escrowContrib_le_of_dest F.destPostData
          · exact escrowContrib_le_of_frame (F.frame k hkV hkD)
      · -- Op 9: CloseProposal
        have hLen := hMin.2.2.2.2.2.2.2.2.2.1 hOp
        rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨dest, rest⟩⟩⟩
        all_goals try (simp at hLen)
        have F := closeProp_step_facts hB hPos hOp hOk
        have hNePR : realmKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNePV : vaultKey ≠ prop.key := by
          intro hEq
          subst hEq
          have hS := F.propSz
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hRealmPost : ∃ r', (runGov c pid (prop :: realm :: dest :: rest) sg ix).accts realmKey = some r' ∧
            r'.owner = pid ∧ r'.data.size = GovRealm.size.toNat ∧
            (GovRealm.readBytes r'.data).magic = GOV_REALM_MAGIC ∧
            (GovRealm.readBytes r'.data).escrowVault = vaultKey ∧ r'.lamports ≠ 0 := by
          by_cases hD : realmKey = dest.key
          · subst hD
            obtain ⟨r', hLk, hO', hDat', hL'⟩ := F.destPostLive rA hR hRLam
            exact ⟨r', hLk, hO'.trans hRO, hDat' ▸ hRSz, hDat' ▸ hRMag, hDat' ▸ hRV, hL'⟩
          · exact ⟨rA, acct_eq_of_frame (F.frame realmKey hNePR hD) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
        have hVaultPost : ∃ v', (runGov c pid (prop :: realm :: dest :: rest) sg ix).accts vaultKey = some v' ∧
            v'.owner = splTokenProgId ∧ v'.data.size = 165 ∧ v'.splOwner = escAuth ∧ v'.splDelegateOpt = 0 ∧
            v'.splIsNative = 0 ∧ v'.splState = 1 ∧ v'.lamports ≠ 0 ∧
            vaultSplBalance c.accts vaultKey ≤ v'.splAmount.toNat := by
          by_cases hD : vaultKey = dest.key
          · subst hD
            obtain ⟨v', hLk, hO', hDat', hL'⟩ := F.destPostLive vA hV hVLam
            exact ⟨v', hLk, hO'.trans hVO, hDat' ▸ hVSz,
              by simpa [ChainAcct.splOwner, hDat'] using hVSplO,
              by simpa [ChainAcct.splDelegateOpt, hDat'] using hVDel,
              by simpa [ChainAcct.splIsNative, hDat'] using hVNat,
              by simpa [ChainAcct.splState, hDat'] using hVSt,
              hL', by simp [ChainAcct.splAmount, hDat', hVBalPre]⟩
          · exact ⟨vA, acct_eq_of_frame (F.frame vaultKey hNePV hD) hV hVLam,
              hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
        refine realmEscrowSolvent_of_nonIncreasing hInv' hRealmPost hVaultPost (fun k => ?_)
        by_cases hkP : k = prop.key
        · subst hkP
          rw [F.propPostNone, escrowContrib_none]
          exact Nat.zero_le _
        · by_cases hkD : k = dest.key
          · subst hkD
            exact escrowContrib_le_of_dest F.destPostData
          · exact escrowContrib_le_of_frame (F.frame k hkP hkD)
      · -- Op 10: VetoProposal
        have hLen := hMin.2.2.2.2.2.2.2.2.2.2 hOp
        rcases ms with _ | ⟨vetoProp, _ | ⟨origProp, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩⟩
        all_goals try (simp at hLen)
        have hVeto := vetoProposalIff_proved c pid vetoProp origProp realm mint rest sg ix hB hPos hOp
        have hG := hVeto.1.mp hOk
        have hFr := veto_step_frame hB hPos hOp hOk
        have hNe0R : realmKey ≠ vetoProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.1
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNe1R : realmKey ≠ origProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.2.2.2.1
          simp [Chain.acctOrEmpty, hR, hRSz] at hS
          exact absurd hS (by decide)
        have hNe0V : vaultKey ≠ vetoProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.1
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        have hNe1V : vaultKey ≠ origProp.key := by
          intro hEq
          subst hEq
          have hS := hG.2.2.2.2.2.2.1
          simp [Chain.acctOrEmpty, hV, hVSz] at hS
          exact absurd hS (by decide)
        refine realmEscrowSolvent_of_nonIncreasing hInv'
          ⟨rA, acct_eq_of_frame (hFr.2.2 realmKey hNe0R hNe1R) hR hRLam, hRO, hRSz, hRMag, hRV, hRLam⟩
          ⟨vA, acct_eq_of_frame (hFr.2.2 vaultKey hNe0V hNe1V) hV hVLam,
            hVO, hVSz, hVSplO, hVDel, hVNat, hVSt, hVLam, Nat.le_of_eq hVBalPre⟩
          (fun k => ?_)
        by_cases hk0 : k = vetoProp.key
        · subst hk0
          cases hAt : (runGov c pid (vetoProp :: origProp :: realm :: mint :: rest) sg ix).accts vetoProp.key with
          | none => exact Nat.zero_le _
          | some p' =>
            rw [contrib_zero_of_sizeProp (hFr.1 p' hAt)]
            exact Nat.zero_le _
        · by_cases hk1 : k = origProp.key
          · subst hk1
            cases hAt : (runGov c pid (vetoProp :: origProp :: realm :: mint :: rest) sg ix).accts origProp.key with
            | none => exact Nat.zero_le _
            | some p' =>
              rw [contrib_zero_of_sizeProp (hFr.2.1 p' hAt)]
              exact Nat.zero_le _
          · exact escrowContrib_le_of_frame (hFr.2.2 k hk0 hk1)

private theorem closeKept {o : Option ChainAcct} {v vA : ChainAcct} (h : o = some v)
    (he : v.splCloseAuthOpt = vA.splCloseAuthOpt) :
    ∀ v', o = some v' → v'.splCloseAuthOpt = vA.splCloseAuthOpt := by
  intro v' h'
  rw [h] at h'
  cases h'
  exact he

/-- No Governance transaction changes the close-authority option of a live, non-native,
    delegate-free token account owned by an authority that did not sign (the escrow vault). -/
theorem vaultCloseAuth_preserved (c : Chain) (pid vaultKey escAuth : Pubkey) (ms : List TxAccMeta)
    (sg : List Pubkey) (ix : ByteArray) (hB : GovTxBounds c ms sg ix) (hNotSig : escAuth ∉ sg)
    (vA : ChainAcct) (hV : c.accts vaultKey = some vA) (hVSz : vA.data.size = 165)
    (hVSplO : vA.splOwner = escAuth) (hVDel : vA.splDelegateOpt = 0) (hVNat : vA.splIsNative = 0)
    (hVLam : vA.lamports ≠ 0) :
    ∀ v', (runGov c pid ms sg ix).accts vaultKey = some v' → v'.splCloseAuthOpt = vA.splCloseAuthOpt := by
  cases hOk : govOk c pid ms sg ix with
  | false =>
    rw [govOk_false_accts_eq hOk]
    exact closeKept hV rfl
  | true =>
  have hPos : 0 < ix.size := by
    refine Nat.pos_of_ne_zero fun hZero => ?_
    have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inl hZero)).1
    rw [hOk] at hRej
    exact Bool.noConfusion hRej
  have hMin := dispatch_min_accts_core hB hPos hOk
  have hTagLt : (byteArrayRead ix 0).toNat < 11 := by
    refine Nat.lt_of_not_le fun hGe => ?_
    have hRej := (governanceRejectsUnknownOpcode_proved c pid ms sg ix hB (.inr hGe)).1
    rw [hOk] at hRej
    exact Bool.noConfusion hRej
  rcases tag_cases_lt11 hTagLt with hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp | hOp
  · -- Op 0: InitGovRealm
    have hLen := hMin.1 hOp
    rcases ms with _ | ⟨realm, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have F := initRealm_step_facts hB hPos hOp hOk
    have hNeR : vaultKey ≠ realm.key := by
      intro hEq
      subst hEq
      have hS := F.realmSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeR) hV hVLam) rfl
  · -- Op 1: LockVoteCoins
    have hLen := hMin.2.1 hOp
    rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨voter,
      _ | ⟨voterTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have F := lock_step_facts hB hPos hOp hOk
    by_cases hSameV : vaultKey = vault.key
    · subst hSameV
      have hVLam' : (c.acctOrEmpty vault.key).lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hV] using hVLam
      intro v' hAt
      rw [F.vCloseLive hVLam' v' hAt]
      simp [Chain.acctOrEmpty, hV]
    · have hNeEV : vaultKey ≠ escrow.key := by
        intro hEq
        subst hEq
        have hS := F.escSz
        simp [Chain.acctOrEmpty, hV, hVSz] at hS
        exact absurd hS (by decide)
      have hNeVTV : vaultKey ≠ voterTok.key := by
        intro hEq
        subst hEq
        rcases F.vtAuth with hOwnE | hDel1
        · have hSO : vA.splOwner = voter.key := by simpa [Chain.acctOrEmpty, hV] using hOwnE
          rw [hVSplO] at hSO
          exact hNotSig (hSO ▸ F.voterSig)
        · have hD : vA.splDelegateOpt = 1 := by simpa [Chain.acctOrEmpty, hV] using hDel1
          rw [hVDel] at hD
          exact absurd hD (by decide)
      exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeEV hNeVTV hSameV) hV hVLam) rfl
  · -- Op 2: UnlockVoteCoins
    have hLen := hMin.2.2.1 hOp
    rcases ms with _ | ⟨realm, _ | ⟨escrow, _ | ⟨owner,
      _ | ⟨ownerTok, _ | ⟨mint, _ | ⟨vault, _ | ⟨escAuthM, _ | ⟨tok, rest⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have F := unlock_step_facts hB hPos hOp hOk
    by_cases hSameV : vaultKey = vault.key
    · subst hSameV
      have hVLam' : (c.acctOrEmpty vault.key).lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hV] using hVLam
      have hNat' : (c.acctOrEmpty vault.key).splIsNative = 0 := by simpa [Chain.acctOrEmpty, hV] using hVNat
      intro v' hAt
      rw [F.vCloseLive hNat' hVLam' v' hAt]
      simp [Chain.acctOrEmpty, hV]
    by_cases hOT : vaultKey = ownerTok.key
    · subst hOT
      have hVLam' : (c.acctOrEmpty ownerTok.key).lamports ≠ 0 := by simpa [Chain.acctOrEmpty, hV] using hVLam
      intro v' hAt
      rw [F.otCloseLive hVLam' v' hAt]
      simp [Chain.acctOrEmpty, hV]
    have hNeEV : vaultKey ≠ escrow.key := by
      intro hEq
      subst hEq
      have hS := F.escSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeEV hSameV hOT) hV hVLam) rfl
  · -- Op 3: CreateProposal
    have hLen := hMin.2.2.2.1 hOp
    rcases ms with _ | ⟨realm, _ | ⟨prop, _ | ⟨mint, rest⟩⟩⟩
    all_goals try (simp at hLen)
    have F := createProposal_step_facts hB hPos hOp hOk
    have hNeRV : vaultKey ≠ realm.key := by
      intro hEq
      subst hEq
      have hS := F.realmSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    have hNePV : vaultKey ≠ prop.key := by
      intro hEq
      subst hEq
      have hS := F.propSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeRV hNePV) hV hVLam) rfl
  · -- Op 4: CastVote
    have hLen := hMin.2.2.2.2.1 hOp
    rcases ms with _ | ⟨prop, _ | ⟨escrow, _ | ⟨voteRec, _ | ⟨voter, rest⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have F := castVote_step_facts hB hPos hOp hOk
    have hNePV : vaultKey ≠ prop.key := by
      intro hEq
      subst hEq
      have hS := F.propSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    have hNeEV : vaultKey ≠ escrow.key := by
      intro hEq
      subst hEq
      have hS := F.escSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    have hNeVV : vaultKey ≠ voteRec.key := by
      intro hEq
      subst hEq
      have hS := F.vrSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (F.frame vaultKey hNePV hNeEV hNeVV) hV hVLam) rfl
  · -- Op 5: FinalizeProposal
    have hLen := hMin.2.2.2.2.2.1 hOp
    rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩
    all_goals try (simp at hLen)
    have hG := (finalizeProposalIff_proved c pid prop realm mint rest sg ix hB hPos hOp).1.mp hOk
    have hFr := finalize_step_frame hB hPos hOp hOk
    have hNePV : vaultKey ≠ prop.key := by
      intro hEq
      subst hEq
      have hS := hG.2.2.1
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (hFr.2 vaultKey hNePV) hV hVLam) rfl
  · -- Op 6: AllocVoteRecord
    have hLen := hMin.2.2.2.2.2.2.1 hOp
    rcases ms with _ | ⟨payer, _ | ⟨voteRec, _ | ⟨sysProg, rest⟩⟩⟩
    all_goals try (simp at hLen)
    have F := allocVoteRecord_step_facts hB hPos hOp hOk
    exact closeKept (F.preservesNonZeroData vaultKey vA hV (by rw [hVSz]; decide) hVLam) rfl
  · -- Op 7: CloseVoteEscrow
    have hLen := hMin.2.2.2.2.2.2.2.1 hOp
    rcases ms with _ | ⟨escrow, _ | ⟨owner, _ | ⟨dest, rest⟩⟩⟩
    all_goals try (simp at hLen)
    have F := closeEscrow_step_facts hB hPos hOp hOk
    have hNeEV : vaultKey ≠ escrow.key := by
      intro hEq
      subst hEq
      have hS := F.escSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    by_cases hD : vaultKey = dest.key
    · subst hD
      obtain ⟨v', hLk, _, hDat', _⟩ := F.destPostLive vA hV hVLam
      exact closeKept hLk (by simp [ChainAcct.splCloseAuthOpt, hDat'])
    · exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeEV hD) hV hVLam) rfl
  · -- Op 8: CloseVoteRecord
    have hLen := hMin.2.2.2.2.2.2.2.2.1 hOp
    rcases ms with _ | ⟨voteRec, _ | ⟨prop, _ | ⟨voter, _ | ⟨dest, rest⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have F := closeVoteRec_step_facts hB hPos hOp hOk
    have hNeVV : vaultKey ≠ voteRec.key := by
      intro hEq
      subst hEq
      have hS := F.vrSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    by_cases hD : vaultKey = dest.key
    · subst hD
      obtain ⟨v', hLk, _, hDat', _⟩ := F.destPostLive vA hV hVLam
      exact closeKept hLk (by simp [ChainAcct.splCloseAuthOpt, hDat'])
    · exact closeKept (acct_eq_of_frame (F.frame vaultKey hNeVV hD) hV hVLam) rfl
  · -- Op 9: CloseProposal
    have hLen := hMin.2.2.2.2.2.2.2.2.2.1 hOp
    rcases ms with _ | ⟨prop, _ | ⟨realm, _ | ⟨dest, rest⟩⟩⟩
    all_goals try (simp at hLen)
    have F := closeProp_step_facts hB hPos hOp hOk
    have hNePV : vaultKey ≠ prop.key := by
      intro hEq
      subst hEq
      have hS := F.propSz
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    by_cases hD : vaultKey = dest.key
    · subst hD
      obtain ⟨v', hLk, _, hDat', _⟩ := F.destPostLive vA hV hVLam
      exact closeKept hLk (by simp [ChainAcct.splCloseAuthOpt, hDat'])
    · exact closeKept (acct_eq_of_frame (F.frame vaultKey hNePV hD) hV hVLam) rfl
  · -- Op 10: VetoProposal
    have hLen := hMin.2.2.2.2.2.2.2.2.2.2 hOp
    rcases ms with _ | ⟨vetoProp, _ | ⟨origProp, _ | ⟨realm, _ | ⟨mint, rest⟩⟩⟩⟩
    all_goals try (simp at hLen)
    have hG := (vetoProposalIff_proved c pid vetoProp origProp realm mint rest sg ix hB hPos hOp).1.mp hOk
    have hFr := veto_step_frame hB hPos hOp hOk
    have hNe0V : vaultKey ≠ vetoProp.key := by
      intro hEq
      subst hEq
      have hS := hG.2.2.2.1
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    have hNe1V : vaultKey ≠ origProp.key := by
      intro hEq
      subst hEq
      have hS := hG.2.2.2.2.2.2.1
      simp [Chain.acctOrEmpty, hV, hVSz] at hS
      exact absurd hS (by decide)
    exact closeKept (acct_eq_of_frame (hFr.2.2 vaultKey hNe0V hNe1V) hV hVLam) rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
