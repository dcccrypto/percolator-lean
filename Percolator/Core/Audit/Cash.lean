import Percolator.Core.Impl.Cash
import Percolator.Core.Audit.Withdraw

/-!
# Percolator.Core.Audit.Cash

Concise user-facing promises + `*NV` witnesses for DSL deposit ops Op 6 (`depositCollateralHandler`)
and Op 8 (`depositInsuranceHandler`) over REAL compiled `Percolator.Core.dispatch`.
-/
namespace Percolator.Core.Audit

open LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Impl

def DepositCollateralBooksAndOwner : Prop :=
  VaultTransferPromise IxOp.depositCollateral true stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun dexKey _ pData amt =>
      let p0 := PortfolioHeader.readBytes pData
      p0.dex = dexKey ∧ p0.capital.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => d0.totalCapital.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance + amt, totalCapital := d0.totalCapital + amt })
    (fun p0Data p'Data amt =>
      PortfolioHeader.readBytes p'Data =
        { PortfolioHeader.readBytes p0Data with capital := (PortfolioHeader.readBytes p0Data).capital + amt } ∧
      ∀ j : Nat, j < MAX_LEGS.toNat → legAt p'Data j = legAt p0Data j)

def DepositCollateralRejectsUnsigned : Prop :=
  VaultRejectPromise IxOp.depositCollateral stdVaultMs fun owner _ ix sg =>
    owner ∉ sg ∨ (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)

def DepositInsuranceBooksAndSolvency : Prop :=
  VaultTransferPromise IxOp.depositInsurance true stdVaultMs (fun _ ix => byteArrayReadU64 ix 1)
    (fun dexKey _ mData amt =>
      let m0 := Market.readBytes mData
      m0.dex = dexKey ∧ (m0.status = STATUS_ACTIVE ∨ m0.status = STATUS_WINDDOWN) ∧
      m0.insurance.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => d0.totalInsurance.toNat + amt.toNat < 2 ^ 64)
    (fun d0 amt => { d0 with vaultBalance := d0.vaultBalance + amt, totalInsurance := d0.totalInsurance + amt })
    (fun m0Data m'Data amt =>
      Market.readBytes m'Data =
        { Market.readBytes m0Data with insurance := (Market.readBytes m0Data).insurance + amt })

def DepositInsuranceRejectsUnsigned : Prop :=
  VaultRejectPromise IxOp.depositInsurance stdVaultMs fun depositor _ ix sg =>
    depositor ∉ sg ∨ (9 ≤ ix.size ∧ byteArrayReadU64 ix 1 = 0)

def DepositCollateralBooksAndOwnerNV : Prop :=
  VaultBookNV IxOp.depositCollateral true (fun d p o s m v => depositCollateralMetas d p o s m v)
    Dex.totalCapital (fun bs => (PortfolioHeader.readBytes bs).capital) depositCollateralIx

def DepositCollateralRejectsUnsignedNV : Prop :=
  VaultRejectNV IxOp.depositCollateral (fun d p o s m v => depositCollateralMetas d p o s m v)
    (fun dex _ bs => (PortfolioHeader.readBytes bs).dex = dex) depositCollateralIx

def DepositInsuranceBooksAndSolvencyNV : Prop :=
  VaultBookNV IxOp.depositInsurance true (fun d m o s mt v => depositInsuranceMetas d m o s mt v)
    Dex.totalInsurance (fun bs => (Market.readBytes bs).insurance) depositInsuranceIx

def DepositInsuranceRejectsUnsignedNV : Prop :=
  VaultRejectNV IxOp.depositInsurance (fun d m o s mt v => depositInsuranceMetas d m o s mt v)
    (fun dex _ bs => (Market.readBytes bs).dex = dex) depositInsuranceIx

end Percolator.Core.Audit
