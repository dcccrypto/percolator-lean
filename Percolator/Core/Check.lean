import Percolator.Core.Impl.Core
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Core.Impl.Withdraw
import Percolator.Core.Impl.Cash
import Percolator.Core.Impl.VaultPayoutsDsl
import Percolator.Core.Impl.TradeDsl
import Percolator.Core.Impl.LiquidateDsl
import Percolator.Core.Impl.TradeMatcherDsl
import Percolator.Core.Impl.AdminOpsDsl
import Percolator.Core.Impl.InitOpsDsl
import Percolator.Core.Audit.Core
import Percolator.Core.Audit.Withdraw
import Percolator.Core.Audit.Cash
import Percolator.Core.Audit.BufferAndIns
import Percolator.Core.Audit.AdminAndOracle
import Percolator.Core.Audit.WindDown
import Percolator.Core.Audit.TradeAndLiq
import Percolator.Core.Audit.LiquidateDsl
import Percolator.Core.Audit.Ledger
import Percolator.Core.Proofs.Core
import Percolator.Core.Proofs.Withdraw
import Percolator.Core.Proofs.WithdrawNV
import Percolator.Core.Proofs.Cash
import Percolator.Core.Proofs.VaultPayoutsFwd
import Percolator.Core.Proofs.VaultPayoutsNV
import Percolator.Core.Proofs.BufferAndIns
import Percolator.Core.Proofs.AdminAndOracle
import Percolator.Core.Proofs.WindDown
import Percolator.Core.Proofs.TradeAndLiq
import Percolator.Core.Proofs.LiquidateDslNV
import Percolator.Core.Proofs.Ledger
import Percolator.Core.Abi.Core
import Percolator.Core.Abi.BufferAndIns
import Percolator.Core.Abi.AdminAndOracle
import Percolator.Core.Abi.WindDown
import Percolator.Core.Abi.TradeAndLiq
import Percolator.AuditChecker
import LeanSVM.Verify.Hygiene

/-!
# Percolator.Core.Check

Enforces all 5 `#247` audit-surface rules on `Percolator.Core` and runs
`LeanSVM.Verify.Hygiene.auditNamespace` on `Percolator.Core.Audit.` and
`Percolator.Core.Proofs.`.
-/

#core_audit_check Percolator.Core

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Audit." (allowEmpty := true)
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Proofs."
