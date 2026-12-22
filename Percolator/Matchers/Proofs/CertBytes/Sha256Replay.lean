import Percolator.Matchers.Proofs.CertBytes.Sha256Chunks0
import Percolator.Matchers.Proofs.CertBytes.Sha256Chunks1
import Percolator.Matchers.Proofs.CertBytes.Sha256Chunks2

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM Verify LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CertificateSHA256Chunks

private def sc01 := SHA256Chunk.compose shaC_0 shaC_1 rfl
private def sc02 := SHA256Chunk.compose sc01 shaC_2 rfl
private def sc03 := SHA256Chunk.compose sc02 shaC_3 rfl
private def sc04 := SHA256Chunk.compose sc03 shaC_4 rfl
private def sc05 := SHA256Chunk.compose sc04 shaC_5 rfl
private def sc06 := SHA256Chunk.compose sc05 shaC_6 rfl
private def sc07 := SHA256Chunk.compose sc06 shaC_7 rfl
private def sc08 := SHA256Chunk.compose sc07 shaC_8 rfl
private def sc09 := SHA256Chunk.compose sc08 shaC_9 rfl
private def sc10 := SHA256Chunk.compose sc09 shaC_10 rfl

def shaChunk : SHA256Chunk :=
  SHA256Chunk.compose sc10 shaC_11 rfl

def elfSha256 : ByteArray :=
  ByteArray.mk (Verify.sha256StateToBytes shaChunk.finalState).toArray

private theorem hShaPadEq : shaChunk.bytes = Verify.sha256Pad elfBytes.data.toList := by
  decide +kernel

def shaTrace : SHA256Trace elfBytes elfSha256 :=
  ⟨shaChunk, rfl, hShaPadEq, rfl⟩

theorem hElfSize : elfBytes.size = 12176 := by decide +kernel

theorem hElfHex :
    toHex elfSha256 =
      "70b2b05b3b5290f209f510105d405728abdfdaf50d9ab7bd76181e1f2aa5c009" := by
  decide +kernel

end Percolator.Matchers.Proofs.CertBytes
