import Percolator.Matchers.Proofs.CertBytes.ElfReplay
import LeanSVM.Compiler.CertificateSHA256Chunks

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM Verify LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CertificateSHA256Chunks

private abbrev shaBytes_4 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 4096 |>.take 1024

private theorem hShaLen_4 : shaBytes_4.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_4 :
    Verify.sha256CompressBlocks 16 shaBytes_4
   ⟨3819016730, 2490700408, 168390509, 2735623795,
     3110321453, 1829002893, 512953850, 3995826553⟩ =
   ⟨451985807, 3355121900, 1911524959, 2553045908,
     1961215143, 1533773862, 3584626603, 2653113756⟩ := by
  decide +kernel

def shaC_4 : SHA256Chunk :=
  ⟨shaBytes_4, 16,
   ⟨3819016730, 2490700408, 168390509, 2735623795,
     3110321453, 1829002893, 512953850, 3995826553⟩,
   ⟨451985807, 3355121900, 1911524959, 2553045908,
     1961215143, 1533773862, 3584626603, 2653113756⟩,
   hShaLen_4, hShaCmp_4⟩

private abbrev shaBytes_5 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 5120 |>.take 1024

private theorem hShaLen_5 : shaBytes_5.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_5 :
    Verify.sha256CompressBlocks 16 shaBytes_5
   ⟨451985807, 3355121900, 1911524959, 2553045908,
     1961215143, 1533773862, 3584626603, 2653113756⟩ =
   ⟨2137016867, 2544087091, 3275570484, 3410989669,
     913618456, 1764521953, 380745931, 3800186549⟩ := by
  decide +kernel

def shaC_5 : SHA256Chunk :=
  ⟨shaBytes_5, 16,
   ⟨451985807, 3355121900, 1911524959, 2553045908,
     1961215143, 1533773862, 3584626603, 2653113756⟩,
   ⟨2137016867, 2544087091, 3275570484, 3410989669,
     913618456, 1764521953, 380745931, 3800186549⟩,
   hShaLen_5, hShaCmp_5⟩

private abbrev shaBytes_6 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 6144 |>.take 1024

private theorem hShaLen_6 : shaBytes_6.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_6 :
    Verify.sha256CompressBlocks 16 shaBytes_6
   ⟨2137016867, 2544087091, 3275570484, 3410989669,
     913618456, 1764521953, 380745931, 3800186549⟩ =
   ⟨2873268632, 2411777354, 1785906341, 1305962165,
     253370422, 3951029172, 1421335965, 2510212904⟩ := by
  decide +kernel

def shaC_6 : SHA256Chunk :=
  ⟨shaBytes_6, 16,
   ⟨2137016867, 2544087091, 3275570484, 3410989669,
     913618456, 1764521953, 380745931, 3800186549⟩,
   ⟨2873268632, 2411777354, 1785906341, 1305962165,
     253370422, 3951029172, 1421335965, 2510212904⟩,
   hShaLen_6, hShaCmp_6⟩

private abbrev shaBytes_7 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 7168 |>.take 1024

private theorem hShaLen_7 : shaBytes_7.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_7 :
    Verify.sha256CompressBlocks 16 shaBytes_7
   ⟨2873268632, 2411777354, 1785906341, 1305962165,
     253370422, 3951029172, 1421335965, 2510212904⟩ =
   ⟨2620062071, 458777137, 1033904688, 1095474895,
     750329519, 1581535095, 741288956, 990248625⟩ := by
  decide +kernel

def shaC_7 : SHA256Chunk :=
  ⟨shaBytes_7, 16,
   ⟨2873268632, 2411777354, 1785906341, 1305962165,
     253370422, 3951029172, 1421335965, 2510212904⟩,
   ⟨2620062071, 458777137, 1033904688, 1095474895,
     750329519, 1581535095, 741288956, 990248625⟩,
   hShaLen_7, hShaCmp_7⟩

end Percolator.Matchers.Proofs.CertBytes
