import Percolator.Matchers.Proofs.CertBytes.ElfReplay
import LeanSVM.Compiler.CertificateSHA256Chunks

set_option autoImplicit false

namespace Percolator.Matchers.Proofs.CertBytes

open LeanSVM Verify LeanSVM.Compiler.CertificateSHA256
open LeanSVM.Compiler.CertificateSHA256Chunks

private abbrev shaBytes_0 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 0 |>.take 1024

private theorem hShaLen_0 : shaBytes_0.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_0 :
    Verify.sha256CompressBlocks 16 shaBytes_0
   ⟨1779033703, 3144134277, 1013904242, 2773480762,
     1359893119, 2600822924, 528734635, 1541459225⟩ =
   ⟨4101514221, 867216564, 27873206, 3548077093,
     423544657, 474585267, 1354670079, 1174551701⟩ := by
  decide +kernel

def shaC_0 : SHA256Chunk :=
  ⟨shaBytes_0, 16,
   ⟨1779033703, 3144134277, 1013904242, 2773480762,
     1359893119, 2600822924, 528734635, 1541459225⟩,
   ⟨4101514221, 867216564, 27873206, 3548077093,
     423544657, 474585267, 1354670079, 1174551701⟩,
   hShaLen_0, hShaCmp_0⟩

private abbrev shaBytes_1 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 1024 |>.take 1024

private theorem hShaLen_1 : shaBytes_1.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_1 :
    Verify.sha256CompressBlocks 16 shaBytes_1
   ⟨4101514221, 867216564, 27873206, 3548077093,
     423544657, 474585267, 1354670079, 1174551701⟩ =
   ⟨1983877216, 376261800, 2202554617, 3335265255,
     2043853001, 4164497594, 4178835457, 620399583⟩ := by
  decide +kernel

def shaC_1 : SHA256Chunk :=
  ⟨shaBytes_1, 16,
   ⟨4101514221, 867216564, 27873206, 3548077093,
     423544657, 474585267, 1354670079, 1174551701⟩,
   ⟨1983877216, 376261800, 2202554617, 3335265255,
     2043853001, 4164497594, 4178835457, 620399583⟩,
   hShaLen_1, hShaCmp_1⟩

private abbrev shaBytes_2 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 2048 |>.take 1024

private theorem hShaLen_2 : shaBytes_2.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_2 :
    Verify.sha256CompressBlocks 16 shaBytes_2
   ⟨1983877216, 376261800, 2202554617, 3335265255,
     2043853001, 4164497594, 4178835457, 620399583⟩ =
   ⟨511226571, 3212867415, 3137233370, 3427620798,
     2549045084, 3460283376, 4180245935, 2525819938⟩ := by
  decide +kernel

def shaC_2 : SHA256Chunk :=
  ⟨shaBytes_2, 16,
   ⟨1983877216, 376261800, 2202554617, 3335265255,
     2043853001, 4164497594, 4178835457, 620399583⟩,
   ⟨511226571, 3212867415, 3137233370, 3427620798,
     2549045084, 3460283376, 4180245935, 2525819938⟩,
   hShaLen_2, hShaCmp_2⟩

private abbrev shaBytes_3 : List UInt8 :=
  (Verify.sha256Pad elfBytes.data.toList).drop 3072 |>.take 1024

private theorem hShaLen_3 : shaBytes_3.length = 16 * 64 := by decide +kernel

private theorem hShaCmp_3 :
    Verify.sha256CompressBlocks 16 shaBytes_3
   ⟨511226571, 3212867415, 3137233370, 3427620798,
     2549045084, 3460283376, 4180245935, 2525819938⟩ =
   ⟨3819016730, 2490700408, 168390509, 2735623795,
     3110321453, 1829002893, 512953850, 3995826553⟩ := by
  decide +kernel

def shaC_3 : SHA256Chunk :=
  ⟨shaBytes_3, 16,
   ⟨511226571, 3212867415, 3137233370, 3427620798,
     2549045084, 3460283376, 4180245935, 2525819938⟩,
   ⟨3819016730, 2490700408, 168390509, 2735623795,
     3110321453, 1829002893, 512953850, 3995826553⟩,
   hShaLen_3, hShaCmp_3⟩

end Percolator.Matchers.Proofs.CertBytes
