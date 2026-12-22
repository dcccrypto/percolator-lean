import Percolator.Audit.ProgramInstances
import Percolator.Governance.Proofs.GovernanceLock

/-!
# Percolator.Audit.ProgramInstancesGovWitness

A worked Governance trace through `govOutsideStep`: after `InitGovRealm` the new voter's token
account is empty; a SPL Token transfer by somebody else funds it; the voter then locks the coins.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Svm.Decl LeanSVM.Svm.WitnessKit LeanSVM.Verify
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.DslLiveness
open Percolator Percolator.GovernanceModule Percolator.Governance.Impl Percolator.Governance.Audit
open Percolator.Governance.Abi Percolator.Governance.Proofs

private abbrev funderKey : Pubkey := ⟨137, 138, 139, 140⟩

/-- Before `InitGovRealm`: a fresh realm, an empty vault, a zeroed escrow account, the funder's
    token account holding 1000 coins and the new voter's empty token account. -/
private def startChain : Chain :=
  mkChain
    [ (abiRealmKey, mkFreshRealmAcct)
    , (abiMintKey, mkMintAcct 1000)
    , (abiVaultKey, mkSplTokAcct abiVaultKey abiEscAuthKey 0)
    , (abiEscrowKey, ⟨abiEscrowKey, abiGovPid, 1_000_000, mkZeroBytes VoteEscrow.size.toNat, false⟩)
    , (abiOtherKey, mkSplTokAcct abiOtherKey funderKey 1000)
    , (abiOwnTokKey, mkSplTokAcct abiOwnTokKey abiOwnerKey 0)
    , (abiOwnerKey, abiOwnerAcct)
    , (splTokenProgId, abiSplProgAcct) ]
    10

private def realmChain : Chain := runGov startChain abiGovPid initRealmMs [abiRealmKey] initRealmIx50

/-- `realmChain` after the funder transfers 100 coins to the new voter. -/
private def fundedChain : Chain :=
  { realmChain with
    accts := fun k =>
      if k = abiOtherKey then some (mkSplTokAcct abiOtherKey funderKey 900)
      else if k = abiOwnTokKey then some (mkSplTokAcct abiOwnTokKey abiOwnerKey 100)
      else realmChain.accts k
    keysConsistent := fun k a h => by
      split at h
      · cases h; subst k; rfl
      · split at h
        · cases h; subst k; rfl
        · exact realmChain.keysConsistent k a h }

private theorem start_bounds : GovTxBounds startChain initRealmMs [abiRealmKey] initRealmIx50 :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem start_ok : govOk startChain abiGovPid initRealmMs [abiRealmKey] initRealmIx50 = true := by
  decide +kernel

private theorem start_noEscrow : ∀ k, escrowContrib abiGovPid abiRealmKey k (startChain.accts k) = 0 := by
  intro k
  cases h : startChain.accts k with
  | none => rfl
  | some a =>
    have hMem : ∀ x ∈
        [ mkFreshRealmAcct, mkMintAcct 1000, mkSplTokAcct abiVaultKey abiEscAuthKey 0,
          ⟨abiEscrowKey, abiGovPid, 1_000_000, mkZeroBytes VoteEscrow.size.toNat, false⟩,
          mkSplTokAcct abiOtherKey funderKey 1000, mkSplTokAcct abiOwnTokKey abiOwnerKey 0,
          abiOwnerAcct, abiSplProgAcct ], escrowContrib abiGovPid abiRealmKey x.key (some x) = 0 := by
      decide +kernel
    have hk := startChain.keysConsistent k a h
    simp only [startChain, mkChain, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    refine hk ▸ hMem p.2 ?_
    have := List.mem_of_find?_eq_some hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem realm_keeps {k : Pubkey} {a : ChainAcct} (hk : k ≠ abiRealmKey)
    (ha : startChain.accts k = some a) (hL : a.lamports ≠ 0) : realmChain.accts k = some a :=
  acct_eq_of_frame ((initRealm_step_facts (mint := ⟨abiMintKey, false⟩)
    (vault := ⟨abiVaultKey, false⟩) (tok := ⟨splTokenProgId, false⟩) (rest := []) start_bounds
    (by decide) (by decide) start_ok).frame k hk) ha hL

private theorem funded_outside :
    govOutsideStep abiGovPid abiVaultKey abiEscAuthKey realmChain fundedChain := by
  have hF : realmChain.accts abiOtherKey = some (mkSplTokAcct abiOtherKey funderKey 1000) :=
    realm_keeps (by decide) rfl (by decide)
  have hV : realmChain.accts abiOwnTokKey = some (mkSplTokAcct abiOwnTokKey abiOwnerKey 0) :=
    realm_keeps (by decide) rfl (by decide)
  have other : ∀ k, k ≠ abiOtherKey → k ≠ abiOwnTokKey → fundedChain.accts k = realmChain.accts k := by
    intro k h1 h2
    simp [fundedChain, h1, h2]
  have touched : ∀ k a, realmChain.accts k = some a → a.owner ≠ splTokenProgId →
      k ≠ abiOtherKey ∧ k ≠ abiOwnTokKey := by
    intro k a ha hO
    constructor <;> rintro rfl
    · rw [hF] at ha; cases ha; exact hO rfl
    · rw [hV] at ha; cases ha; exact hO rfl
  refine ⟨splTokenProgId, by decide, ⟨Nat.le_refl _, ?_, ?_, ?_⟩, fun _ => ?_⟩
  · intro k a ha hO
    obtain ⟨h1, h2⟩ := touched k a ha hO
    exact ⟨a.lamports, Nat.le_refl _, (other k h1 h2).trans ha⟩
  · intro target k a' hT hOld hPost hO
    exfalso
    by_cases h1 : k = abiOtherKey
    · subst h1
      cases hPost
      rcases hOld with hN | ⟨a, ha, hne⟩
      · rw [hF] at hN; cases hN
      · rw [hF] at ha; cases ha; exact hne hO
    by_cases h2 : k = abiOwnTokKey
    · subst h2
      cases hPost
      rcases hOld with hN | ⟨a, ha, hne⟩
      · rw [hV] at hN; cases hN
      · rw [hV] at ha; cases ha; exact hne hO
    rw [other k h1 h2] at hPost
    rcases hOld with hN | ⟨a, ha, hne⟩
    · rw [hPost] at hN; cases hN
    · rw [hPost] at ha; cases ha; exact hne hO
  · intro _
    refine ⟨[funderKey], fun s hs => ?_, fun k a ha hInit => ?_⟩
    · rw [List.mem_singleton] at hs
      subst hs
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact h (by decide)
    · by_cases h1 : k = abiOtherKey
      · subst h1
        rw [hF] at ha; cases ha
        refine .inr (.inl ?_)
        rw [show (mkSplTokAcct abiOtherKey funderKey 1000).splOwner = funderKey by decide +kernel]
        exact List.mem_singleton_self _
      refine .inl ?_
      by_cases h2 : k = abiOwnTokKey
      · subst h2
        rw [hV] at ha; cases ha
        exact ⟨mkSplTokAcct abiOwnTokKey abiOwnerKey 100, rfl,
          ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      exact ⟨a, (other k h1 h2).trans ha, hInit, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩
  · intro a a' ha _ _ _ _ hNat hLam hPost
    rw [other abiVaultKey (by decide) (by decide), ha] at hPost
    cases hPost
    exact ⟨hNat, hLam⟩

private abbrev lockSigners : List Pubkey := [abiOwnerKey, abiEscrowKey]

private theorem funded_bounds : GovTxBounds fundedChain lockMs lockSigners (lockVoteIx 100) :=
  ⟨⟨by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

private theorem funded_ok :
    govOk fundedChain abiGovPid lockMs lockSigners (lockVoteIx 100) = true := by
  decide +kernel

private theorem funded_noCollision :
    NoEscrowPdaCollision fundedChain abiGovPid abiRealmKey abiEscAuthKey lockMs := by
  intro m hm hNe a hOwn hSz hMag
  have h : ∀ m ∈ lockMs, m.key ≠ abiRealmKey →
      ¬ ((fundedChain.acctOrEmpty m.key).owner = abiGovPid ∧
        (fundedChain.acctOrEmpty m.key).data.size = GovRealm.size.toNat ∧
        (GovRealm.readBytes (fundedChain.acctOrEmpty m.key).data).magic = GOV_REALM_MAGIC) := by
    decide +kernel
  exact absurd ⟨hOwn, hSz, hMag⟩ (h m hm hNe)

/-- **Worked trace for a voter funded after `InitGovRealm`.** `c1` is a genesis state of the
    contract where the voter's token account is empty; an SPL Token transfer by another key gives it
    100 coins (`govOutsideStep`); the voter's `LockVoteCoins` of 100 then succeeds, credits the
    escrow and the vault with 100, and the realm is solvent. -/
theorem gov_new_voter_lock_trace :
    ∃ (pid realm vault auth escrow voter voterTok mint : Pubkey) (sg : List Pubkey)
      (c1 c2 c3 : Chain),
      let ms := lockVoteMetas realm escrow voter voterTok mint vault
      let K := govContract pid realm vault auth
      K.Genesis c1 ∧ (c1.acctOrEmpty voterTok).splAmount = 0 ∧
      govOutsideStep pid vault auth c1 c2 ∧ (c2.acctOrEmpty voterTok).splAmount = 100 ∧
      voter ∈ sg ∧ govOk c2 pid ms sg (lockVoteIx 100) = true ∧
      K.Step (fun _ => False) (fun _ => False) (· ≠ auth) c1 .externalBenign c2 ∧
      K.Step (fun _ => False) (fun _ => False) (· ≠ auth) c2 (.tx ms sg (lockVoteIx 100)) c3 ∧
      (VoteEscrow.readBytes (c3.acctOrEmpty escrow).data).amount.toNat = 100 ∧
      (c3.acctOrEmpty vault).splAmount = 100 ∧
      RealmEscrowSolvent pid realm vault auth c3.accts := by
  have hGen : (govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey).Genesis realmChain :=
    ⟨startChain, ⟨abiMintKey, false⟩, ⟨splTokenProgId, false⟩, [], [abiRealmKey], initRealmIx50,
      start_bounds, by decide, by decide, start_ok, by decide, by decide, by decide +kernel,
      start_noEscrow, by decide +kernel, rfl⟩
  have keep : ∀ k a, k ≠ abiRealmKey → k ≠ abiOtherKey → k ≠ abiOwnTokKey →
      startChain.accts k = some a → a.lamports ≠ 0 → fundedChain.accts k = some a := by
    intro k a h1 h2 h3 ha hL
    simp only [fundedChain, h2, h3, ↓reduceIte]
    exact realm_keeps h1 ha hL
  have hEsc := keep abiEscrowKey _ (by decide) (by decide) (by decide) rfl (by decide)
  have hVault := keep abiVaultKey _ (by decide) (by decide) (by decide) rfl (by decide)
  have hTok : fundedChain.accts abiOwnTokKey =
      some (mkSplTokAcct abiOwnTokKey abiOwnerKey 100) := rfl
  have hLive : LiveKeys fundedChain [abiEscrowKey, abiOwnTokKey, abiVaultKey] := by
    intro k hk a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · rw [hEsc] at ha; cases ha; decide
    · rw [hTok] at ha; cases ha; decide
    · rw [hVault] at ha; cases ha; decide
  have hStep : (govContract abiGovPid abiRealmKey abiVaultKey abiEscAuthKey).Step
      (fun _ => False) (fun _ => False) (· ≠ abiEscAuthKey) fundedChain
      (.tx lockMs lockSigners (lockVoteIx 100))
      (govProgram.run fundedChain abiGovPid lockMs lockSigners (lockVoteIx 100)) :=
    .tx _ _ _ _ ⟨funded_bounds, by decide, funded_noCollision⟩ (by decide)
      (by rw [govProgram_ok]; exact funded_ok)
  have hReach := ReachChain.cons (gov_outside_step (realm := abiRealmKey) funded_outside)
    (.single hStep)
  have hSolv := gov_solvency_trace hGen hReach
  rw [govProgram_run] at hStep hSolv
  have hLock := lockVoteCoinsExactCredit_proved fundedChain abiGovPid
    ⟨abiRealmKey, false⟩ ⟨abiEscrowKey, true⟩ ⟨abiOwnerKey, false⟩ ⟨abiOwnTokKey, true⟩
    ⟨abiMintKey, false⟩ ⟨abiVaultKey, true⟩ ⟨splTokenProgId, false⟩ [] lockSigners
    (lockVoteIx 100) funded_bounds hLive (by decide) (by decide) funded_ok
  obtain ⟨_, _, _, _, _, _, _, hEscPost, _, _, _, _, hVaultPost, _⟩ := hLock
  obtain ⟨e', hAt, _, _, _, _, _, _, hAmt⟩ := hEscPost (by
    simp only [Chain.acctOrEmpty, hEsc]; decide)
  have hMag : (VoteEscrow.readBytes (fundedChain.acctOrEmpty abiEscrowKey).data).magic = 0 := by
    simp only [Chain.acctOrEmpty, hEsc]; decide +kernel
  have hIx : byteArrayReadU64 (lockVoteIx 100) 1 = 100 := by decide +kernel
  have hVaultPre : (fundedChain.acctOrEmpty abiVaultKey).splAmount = 0 := by
    simp only [Chain.acctOrEmpty, hVault]; decide +kernel
  refine ⟨abiGovPid, abiRealmKey, abiVaultKey, abiEscAuthKey, abiEscrowKey, abiOwnerKey,
    abiOwnTokKey, abiMintKey, lockSigners, realmChain, fundedChain, _, hGen, ?_, funded_outside,
    ?_, by decide, funded_ok, gov_outside_step (realm := abiRealmKey) funded_outside, hStep,
    ?_, ?_, hSolv⟩
  · have h : realmChain.accts abiOwnTokKey = some (mkSplTokAcct abiOwnTokKey abiOwnerKey 0) :=
      realm_keeps (by decide) rfl (by decide)
    simp only [Chain.acctOrEmpty, h]; decide +kernel
  · simp only [Chain.acctOrEmpty, hTok]; decide +kernel
  · have hAt' : (runGov fundedChain abiGovPid lockMs lockSigners (lockVoteIx 100)).accts
        abiEscrowKey = some e' := hAt
    unfold Chain.acctOrEmpty
    rw [hAt']
    simp only [hMag, ↓reduceIte, hIx] at hAmt
    exact hAmt
  · have h : ((runGov fundedChain abiGovPid lockMs lockSigners (lockVoteIx 100)).acctOrEmpty
        abiVaultKey).splAmount = (fundedChain.acctOrEmpty abiVaultKey).splAmount +
          byteArrayReadU64 (lockVoteIx 100) 1 :=
      hVaultPost (by simp only [Chain.acctOrEmpty, hVault]; decide)
    rw [h, hVaultPre, hIx]
    rfl

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
#print axioms Percolator.Audit.gov_new_voter_lock_trace
#print axioms Percolator.Audit.gov_solvency_trace
