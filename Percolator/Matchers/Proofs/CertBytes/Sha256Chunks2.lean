import Percolator.Matchers.Proofs.CertBytes.ElfReplay
import LeanSVM.Compiler.CertificateSHA256Chunks

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM Verify LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CertificateSHA256Chunks

private abbrev shaBytes_8 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 8192 |>.take 1024

private theorem hShaLen_8 : shaBytes_8.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_8 :
    Verify.sha256CompressBlocks 16 shaBytes_8
   ⟨2620062071, 458777137, 1033904688, 1095474895,
     750329519, 1581535095, 741288956, 990248625⟩ =
   ⟨1782726694, 1882968419, 972142622, 4008710704,
     3116611731, 1592917216, 2862460848, 63412235⟩ := by
  decide +kernel

def shaC_8 : SHA256Chunk :=
  ⟨shaBytes_8, 16,
   ⟨2620062071, 458777137, 1033904688, 1095474895,
     750329519, 1581535095, 741288956, 990248625⟩,
   ⟨1782726694, 1882968419, 972142622, 4008710704,
     3116611731, 1592917216, 2862460848, 63412235⟩,
   hShaLen_8, hShaCmp_8⟩

private abbrev shaBytes_9 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 9216 |>.take 1024

private theorem hShaLen_9 : shaBytes_9.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_9 :
    Verify.sha256CompressBlocks 16 shaBytes_9
   ⟨1782726694, 1882968419, 972142622, 4008710704,
     3116611731, 1592917216, 2862460848, 63412235⟩ =
   ⟨856076356, 3562821063, 3317304608, 1123910735,
     3748932612, 2322105102, 70138285, 3700236593⟩ := by
  decide +kernel

def shaC_9 : SHA256Chunk :=
  ⟨shaBytes_9, 16,
   ⟨1782726694, 1882968419, 972142622, 4008710704,
     3116611731, 1592917216, 2862460848, 63412235⟩,
   ⟨856076356, 3562821063, 3317304608, 1123910735,
     3748932612, 2322105102, 70138285, 3700236593⟩,
   hShaLen_9, hShaCmp_9⟩

private abbrev shaBytes_10 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 10240 |>.take 1024

private theorem hShaLen_10 : shaBytes_10.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_10 :
    Verify.sha256CompressBlocks 16 shaBytes_10
   ⟨856076356, 3562821063, 3317304608, 1123910735,
     3748932612, 2322105102, 70138285, 3700236593⟩ =
   ⟨1038976247, 1842085874, 1325811425, 3109791423,
     2699634933, 3616277588, 1509713383, 3474558845⟩ := by
  decide +kernel

def shaC_10 : SHA256Chunk :=
  ⟨shaBytes_10, 16,
   ⟨856076356, 3562821063, 3317304608, 1123910735,
     3748932612, 2322105102, 70138285, 3700236593⟩,
   ⟨1038976247, 1842085874, 1325811425, 3109791423,
     2699634933, 3616277588, 1509713383, 3474558845⟩,
   hShaLen_10, hShaCmp_10⟩

private abbrev shaBytes_11 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 11264 |>.take 960

private theorem hShaLen_11 : shaBytes_11.length = 15 * 64 := by decide +kernel

private theorem hShaCmp_11 :
    Verify.sha256CompressBlocks 15 shaBytes_11
   ⟨1038976247, 1842085874, 1325811425, 3109791423,
     2699634933, 3616277588, 1509713383, 3474558845⟩ =
   ⟨1890758747, 995266802, 167055376, 1564497704,
     2883574517, 228243389, 1981292063, 715505673⟩ := by
  decide +kernel

def shaC_11 : SHA256Chunk :=
  ⟨shaBytes_11, 15,
   ⟨1038976247, 1842085874, 1325811425, 3109791423,
     2699634933, 3616277588, 1509713383, 3474558845⟩,
   ⟨1890758747, 995266802, 167055376, 1564497704,
     2883574517, 228243389, 1981292063, 715505673⟩,
   hShaLen_11, hShaCmp_11⟩

end Percolator.Matchers.Proofs.CertBytes
