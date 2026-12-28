import Companions.PoolTaken
/-! Entry points of one handler each, so that a build that is refused says where. Not a program. -/
namespace Companions.PoolTakenProbe
open LeanSVM
open Companions.PoolTaken
def take (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleTake input) s
def fill (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleFillTaken input) s
def endt (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handleEndTaken input) s
def gates (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (do let g ← loadU64 input 0; gateSizes g g g g; gateRoom g g g g g; gateCap g g; gateFee g g g; gateMoney g g g g; gatePool g g g g) s
end Companions.PoolTakenProbe
