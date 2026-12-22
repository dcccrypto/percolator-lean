import Percolator.Audit.ExitStep
import LeanSVM.Verify.DslLedgerExt
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Audit.ExitStepToken2022

`ExitStepIff` indexed by a token flavor that also records the Token-2022 KYC mint policy
(`percolator-lean#331`, Half 1).

`TokFlavor` refines `TokenFlavor` from `Percolator.Audit.ExitStep`, which is left unchanged.
`classic` pairs the entrypoint with `defaultCpiHandler` and `.splTransfer`, and `t22 allowKyc`
pairs it with `token2022CpiHandler` and `.splTransfer2022`. `ExitStepIffTok` also requires the
declared effect to carry the same flavor, and requires every enabled `Pre` state to have its mint
inside the domain of `allowKyc`. A `t22 false` statement is the stronger one.

The mint-extension rejection lemmas below are about the declarative `CpiEffect` model. A compiled
program that runs the transfer without those checks does not inherit them.
-/

set_option autoImplicit false

namespace Percolator.Audit

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.VerifiedCpiHandler
open LeanSVM.Verify.DslMultiWrite LeanSVM.Verify.DslCpiEffect LeanSVM.Verify.DslCpiEffectExt
open LeanSVM.Verify.DslSplForward LeanSVM.Verify.DslSplSelfAuth
open LeanSVM.Verify.DslTrailAndMatcher LeanSVM.Verify.DslTrailAndMatcherExt
open LeanSVM.Verify.DslLiveness LeanSVM.Verify.DslLedger
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.TxForward
open LeanSVM.Token2022 LeanSVM.Token2022.ExtensionType LeanSVM.Verify.Token2022Specs
open LeanSVM.Verify.DslLedgerExt LeanSVM.Verify.DslCpiEffect.CpiEffect

/-- Token flavor with the Token-2022 mint policy. -/
inductive TokFlavor where
  | classic
  | t22 (allowKyc : Bool)
  deriving DecidableEq, Repr

/-- The `TokenFlavor` of `ExitStep` underlying a `TokFlavor`. -/
def TokFlavor.toBase : TokFlavor → TokenFlavor
  | .classic => .classic
  | .t22 _   => .token2022

/-- CPI runtime handler of a flavor. -/
def TokFlavor.handler (tok : TokFlavor) : VerifyCpiHandler :=
  tok.toBase.handler

/-- Declarative CPI effect of a flavor. -/
def TokFlavor.effect {ι α β : Type} (tok : TokFlavor) (spl : SplTransferCall ι α β) :
    CpiEffect ι α β :=
  match tok with
  | .classic => .splTransfer spl
  | .t22 allowKyc => .splTransfer2022 spl allowKyc

/-- `eff`, when present, declares the token flavor underlying `tok`. -/
def TokFlavor.Admits {n : Nat} (tok : TokFlavor) (eff : Option (SplEffectSpec n)) : Prop :=
  ∀ e, eff = some e → e.flavor = tok.toBase

/-- Mint domain of a flavor: none for `classic`, and lean-svm's `mint2022BytesOk` under the
    KYC policy of `t22 allowKyc`. Owner and decimals are read back from the mint itself. -/
def TokFlavor.MintOk : TokFlavor → ChainAcct → Prop
  | .classic, _ => True
  | .t22 allowKyc, m => mint2022BytesOk m m.owner (byteArrayRead m.data 44) allowKyc = true

/-- `ExitStepIff` for `entrypoint` run under the CPI handler of `tok`, where `eff` declares the
    matching flavor and every enabled `Pre` state has its `mint` slot inside `tok.MintOk`. -/
def ExitStepIffTok {n : Nat} (tok : TokFlavor) (entrypoint : Ptr → SolanaM Unit) (op : UInt8)
    (roles : Fin n → DupRole) (mint : Fin n)
    (Pre : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (eff : Option (SplEffectSpec n))
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)) : Prop :=
  tok.Admits eff ∧ (∀ x s c, Pre x s c → Enabled x s c → tok.MintOk (x.acct mint)) ∧
    ExitStepIff ⟨entrypoint, tok.handler⟩ op roles Pre Enabled eff Eff

/-- lean-svm's dynamic self-authority precondition places its mint inside the matching domain. -/
theorem TokFlavor.mintOk_of_dynSelfAuth {ι α β : Type} {spl : SplTransferCall ι α β}
    {allowKyc : Bool} {x : Query.Inputs ι} {v : α} {pid : Pubkey}
    (pre : SplChainPreDynSelfAuth spl allowKyc x v pid) :
    (TokFlavor.t22 allowKyc).MintOk (x.acct spl.mint) := by
  unfold TokFlavor.MintOk mint2022BytesOk
  rcases pre with ⟨v1, hKyc | h0⟩ | t22
  · simp [v1.mintInit, v1.mintSz, hKyc, BASE_MINT_SIZE]
  · simp [v1.mintInit, v1.mintSz, h0, BASE_MINT_SIZE]
  · rcases t22.mintFrzOpt with h0 | ⟨hKyc, _⟩
    · simp [t22.mintInit, t22.mintSz, h0, BASE_MINT_SIZE]
    · simp [t22.mintInit, t22.mintSz, hKyc, BASE_MINT_SIZE]

/-- An enabled handler under the dynamic self-authority pre has its mint inside the domain. -/
theorem TokFlavor.mintOk_of_enabled {ι α β : Type} {len : UInt64}
    {h : VerifiedCpiEffectHandler ι len α β} {spl : SplTransferCall ι α β} {allowKyc : Bool}
    {x : Query.Inputs ι} {slot : UInt64} {pid : Pubkey}
    (pre : ∀ v res fs₁ fs₂, h.eval x slot = .ok (v, res, fs₁, fs₂) →
      SplChainPreDynSelfAuth spl allowKyc x v pid)
    (hOk : (h.eval x slot).isOk = true) :
    (TokFlavor.t22 allowKyc).MintOk (x.acct spl.mint) := by
  generalize hEval : h.eval x slot = r at hOk
  cases r with
  | error e => cases hOk
  | ok r =>
    obtain ⟨v, res, fs₁, fs₂⟩ := r
    exact TokFlavor.mintOk_of_dynSelfAuth (pre v res fs₁ fs₂ hEval)

/-- Introduce `ExitStepIffTok` from an `ExitStepIff` whose `Pre` carries the dynamic
    self-authority clause over the handler view `view` and whose `Enabled` is `h.eval` success. -/
theorem ExitStepIffTok.of_dyn {n : Nat} {ι α β : Type} {len : UInt64}
    {h : VerifiedCpiEffectHandler ι len α β} {spl : SplTransferCall ι α β} {allowKyc : Bool}
    {view : Query.Inputs (Fin n) → Query.Inputs ι} {Q : Query.Inputs (Fin n) → Prop}
    {entrypoint : Ptr → SolanaM Unit} {op : UInt8} {roles : Fin n → DupRole} {mint : Fin n}
    {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (hMint : ∀ x, (view x).acct spl.mint = x.acct mint)
    (hEff : (TokFlavor.t22 allowKyc).Admits eff)
    (hStep : ExitStepIff ⟨entrypoint, token2022CpiHandler⟩ op roles
      (fun x _ _ => Q x ∧ ∀ v res fs₁ fs₂, h.eval (view x) 0 = .ok (v, res, fs₁, fs₂) →
        SplChainPreDynSelfAuth spl allowKyc (view x) v x.pid)
      (fun x _ _ => (h.eval (view x) 0).isOk = true) eff Eff) :
    ExitStepIffTok (.t22 allowKyc) entrypoint op roles mint
      (fun x _ _ => Q x ∧ ∀ v res fs₁ fs₂, h.eval (view x) 0 = .ok (v, res, fs₁, fs₂) →
        SplChainPreDynSelfAuth spl allowKyc (view x) v x.pid)
      (fun x _ _ => (h.eval (view x) 0).isOk = true) eff Eff :=
  ⟨hEff, fun x _ _ hPre hEn => hMint x ▸ TokFlavor.mintOk_of_enabled hPre.2 hEn, hStep⟩

/-- An 82-byte Token-2022 mint with 6 decimals and a freeze authority. -/
def freezeAuthMint : ChainAcct :=
  ⟨default, splToken2022ProgId, 1,
    ⟨⟨List.replicate 44 0 ++ [6, 1, 1] ++ List.replicate 35 0⟩⟩, false⟩

/-- The two KYC policies have different mint domains: a freeze authority separates them. -/
theorem TokFlavor.mintOk_t22_separates :
    (TokFlavor.t22 true).MintOk freezeAuthMint ∧ ¬ (TokFlavor.t22 false).MintOk freezeAuthMint := by
  unfold TokFlavor.MintOk
  decide +kernel

/-- The `classic` flavor is the ordinary `ExitStepIff` under `defaultCpiHandler`, together with
    the requirement that `eff` declares the classic flavor. -/
theorem exitStepIffTok_classic {n : Nat} (entrypoint : Ptr → SolanaM Unit) (op : UInt8)
    (roles : Fin n → DupRole) (mint : Fin n)
    (Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop)
    (eff : Option (SplEffectSpec n))
    (Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)) :
    ExitStepIffTok .classic entrypoint op roles mint Pre Enabled eff Eff ↔
      TokFlavor.classic.Admits eff ∧
        ExitStepIff ⟨entrypoint, defaultCpiHandler⟩ op roles Pre Enabled eff Eff :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ _ _ _ _ => trivial, h.2⟩⟩

/-- Liveness of a Token-2022 instance: an enabled transaction succeeds and commits `Eff`. -/
theorem ExitStepIffTok.t22_live {n : Nat} {allowKyc : Bool} {entrypoint : Ptr → SolanaM Unit}
    {op : UInt8} {roles : Fin n → DupRole} {mint : Fin n}
    {Pre Enabled : Query.Inputs (Fin n) → Scope → Chain → Prop} {eff : Option (SplEffectSpec n)}
    {Eff : Query.Inputs (Fin n) → Scope → Chain → (Pubkey → Option ChainAcct)}
    (h : ExitStepIffTok (.t22 allowKyc) entrypoint op roles mint Pre Enabled eff Eff)
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    (S : PrefixWithDup n roles c ms sg ix pid)
    (hPos : 0 < ix.size) (hOp : byteArrayRead ix 0 = op) :
    let x := Query.inputs c ms sg ix pid (resolvedSlotIdx roles ms S.lenLe)
    let s : Scope := ⟨pid, ms, sg⟩
    let P : ProgramDispatch := ⟨entrypoint, token2022CpiHandler⟩
    Pre x s c → Enabled x s c → SplPre eff x c →
      P.ok c pid ms sg ix = true ∧ (P.run c pid ms sg ix).accts = Eff x s c := by
  intro x s P hPre hEn hSpl
  have hStep := h.2.2.1 c pid ms sg ix S hPos hOp hPre
  exact ⟨hStep.1.mpr ⟨hEn, hSpl⟩, hStep.2.2.2 ⟨hEn, hSpl⟩⟩

/-- Vault solvency is preserved by any declarative handler whose effect is the `t22` effect.
    This is `verifiedCpiEffect_spl2022_preserves_solvency` stated through `TokFlavor.effect`.
    Its `hDist` premise is unsatisfiable for `payoutEffHandler`, whose `distinct` list is `[]`, so
    this generic lemma does not apply to the Core payout instances. -/
theorem t22_preserves_solvency {ι α β : Type} [DecidableEq ι] {len : UInt64}
    {c : Chain} {pda : Pubkey → Pubkey → Prop} {s : Scope} {ok : Bool}
    {result : Pubkey → Option ChainAcct}
    (isDeposit : Bool) (h : VerifiedCpiEffectHandler ι len α β) (L : LedgerSpec)
    (vaultKey : Pubkey) (spl : SplTransferCall ι α β) (allowKyc : Bool)
    (hEff : h.effect = (TokFlavor.t22 allowKyc).effect spl)
    (x : Query.Inputs ι) (slot : UInt64)
    (step : (h.model x slot c.acctOrEmpty).Outcome pda s c ok result)
    (hDist : (h.first, h.second) ∈ h.distinct ∨ (h.second, h.first) ∈ h.distinct)
    (hVaultSide : if isDeposit then vaultKey = x.key spl.dst else vaultKey = x.key spl.src)
    (hVaultNe₁ : vaultKey ≠ x.key h.first) (hVaultNe₂ : vaultKey ≠ x.key h.second)
    (hVaultLive : ∀ r, c.accts vaultKey = some r → r.lamports ≠ 0)
    (hSplOut : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
      (q = x.key spl.src ∨ q = x.key spl.dst) → L.contrib q (result q) = L.contrib q (c.accts q))
    (live : ∀ q ∈ L.keys, q ≠ x.key h.first → q ≠ x.key h.second →
      q ≠ x.key spl.src → q ≠ x.key spl.dst → ∀ r, c.accts q = some r → r.lamports ≠ 0)
    (hSolv : L.Solvent vaultKey c.accts)
    (hLocal : ∀ a bVal fs₁ fs₂, ok = true → h.eval x slot = .ok (a, bVal, fs₁, fs₂) →
      let amt := (spl.amount a bVal).toNat
      if isDeposit then
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts + amt
      else
        L.singleContrib (x.key h.first) result + L.singleContrib (x.key h.second) result + amt ≤
          L.singleContrib (x.key h.first) c.accts + L.singleContrib (x.key h.second) c.accts) :
    L.Solvent vaultKey result :=
  verifiedCpiEffect_spl2022_preserves_solvency isDeposit h L vaultKey spl allowKyc hEff x slot step
    hDist hVaultSide hVaultNe₁ hVaultNe₂ hVaultLive hSplOut live hSolv hLocal

/-- The `t22` model effect rejects a mint carrying `PermanentDelegate`, under either KYC policy. -/
theorem t22_effect_rejects_permanentDelegate {ι α β : Type} {spl : SplTransferCall ι α β}
    (allowKyc : Bool) {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    {payload : UInt64}
    (hLong : mid.readU64 (cur.slot spl.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot spl.mint)) PermanentDelegate
      (mid.readU64 (cur.slot spl.mint + ABI.accDataLenOffset) - TLV_START_OFF)
      TLV_START_OFF payload) :
    ((TokFlavor.t22 allowKyc).effect spl).toAfter a slot b cur mid ≠ .ok () post :=
  runSplTransfer2022_rejects_permanentDelegate allowKyc hLong hExt

/-- The `t22` model effect rejects a mint carrying any of the accounting or ABI extensions. -/
theorem t22_effect_rejects_accounting_ext {ι α β : Type} {spl : SplTransferCall ι α β}
    {allowKyc : Bool} {a : α} {slot : UInt64} {b : β} {cur : Query.Cursor ι} {mid post : SvmState}
    {ty : UInt16} {payload : UInt64}
    (hLong : mid.readU64 (cur.slot spl.mint + ABI.accDataLenOffset) ≠ BASE_MINT_SIZE)
    (hTy : ty ∈ [TransferFeeConfig, TransferHook, Pausable, ScaledUiAmount, InterestBearingConfig,
      NonTransferable, ConfidentialTransferMint, ConfidentialTransferFeeConfig, ConfidentialMintBurn,
      MintCloseAuthority, PermissionedBurn])
    (hExt : ExtensionAt mid (AccountView.dataPtr (cur.slot spl.mint)) ty
      (mid.readU64 (cur.slot spl.mint + ABI.accDataLenOffset) - TLV_START_OFF)
      TLV_START_OFF payload) :
    ((TokFlavor.t22 allowKyc).effect spl).toAfter a slot b cur mid ≠ .ok () post :=
  runSplTransfer2022_rejects_accounting_ext hLong hTy hExt

end Percolator.Audit

#eval LeanSVM.Verify.Hygiene.auditCurrentModule "Percolator.Audit."
