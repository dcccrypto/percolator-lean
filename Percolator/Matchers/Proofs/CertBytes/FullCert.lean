import Percolator.Matcher
import Percolator.Matchers.Proofs.CertBytes.LowerReplay
import Percolator.Matchers.Proofs.CertBytes.OptReplay
import Percolator.Matchers.Proofs.CertBytes.MachReplay
import Percolator.Matchers.Proofs.CertBytes.ElfReplay
import Percolator.Matchers.Proofs.CertBytes.Sha256Replay
import Percolator.Matchers.Proofs.CertBytes.SpillReplay
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Compiler.HostSafeCert
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM SBPF Verify Compiler StrictElfDischargeCursor HostSafeCert
open LowerReachEndToEnd ExecutionContract

def fullCert : FullCursorReplayCertificate :=
  { lowerReplay := lowerReplay,
    optReplay := optReplay,
    hOptLink := rfl,
    machineReplay := machReplay,
    hMachLink := rfl,
    elfBytes := elfBytes,
    elfReplay := elfReplay,
    hReadback := hReadback,
    elfSha256 := elfSha256,
    shaTrace := shaTrace,
    expectedSize := 12176,
    expectedSha256Hex := "70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009",
    hSize := hElfSize,
    hHex := hElfHex,
    cursorBundle := cursorBundle,
    hCursorBundle := hCursorBundle,
    hFrameLayout := hFrameLayout,
    hCertFrames := hCertFrames,
    spillCert := spillCert,
    hSpillProgFrame := hSpillProgFrame,
    entryParam := 0,
    hSpillEntryParams := rfl,
    hSpillEntryEnv := rfl,
    syscallPreservesRodata :=
      fun _ _ _ _ _ => HostSafeCert.syscallPreservesRodata_of_checkHostSafePure (by decide +kernel),
    hostSafe :=
      fun _ _ _ _ _ _ => HostSafeCert.hostSafe_of_checkHostSafePure (by decide +kernel) }

/-- Auditor-facing `ChainRefines` theorem for REAL compiled `Percolator.Matcher` (`12,176` B,
    SHA-256 `70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009`), parameterized ONLY
    by `NamedFrontendTcb`. -/
theorem matcher_chainRefines_of_tcb (hTcb : NamedFrontendTcb fullCert Percolator.Matcher.dispatch) :
    LeanSVM.Svm.ChainRefines fullCert.elfBytes fullCert.elfReplay.textChunk.bytes
      fullCert.optReplay.optProg.rodata 0 (fun cpi => cpi = defaultCpiHandler)
      Percolator.Matcher.dispatch :=
  fullCert.toChainRefines_defaultCpi Percolator.Matcher.dispatch (by decide +kernel) hTcb

end Percolator.Matchers.Proofs.CertBytes

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Matchers.Proofs.CertBytes."
