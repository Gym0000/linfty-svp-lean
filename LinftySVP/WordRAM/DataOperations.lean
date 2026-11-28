import LinftySVP.WordRAM.Memory
import LinftySVP.WordRAM.Calls
import LinftySVP.WordRAM.Plain

/-! # Public data movement and bounded address decoding

All three procedures are fixed runtime code. Their certificates preserve the
same caller state and make address bounds explicit; a value-size premise alone
does not assert that an indirect address fits the owned dense table.
-/

noncomputable section

namespace LinftySVP.WordRAM

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

namespace Memory

def loadBody (base pointer positiveSlot negativeSlot : ℕ) : Body :=
  Body.ofBlock (load base pointer positiveSlot negativeSlot) (by
    apply plain_raw
    simp [loadCode, Program.OracleFree])

def Loaded (base cell positiveSlot negativeSlot : ℕ) (m out : Machine.Memory) : Prop :=
  out (ar (ptr positiveSlot)) = m (address base cell 0) ∧
  out (ar (len positiveSlot)) = m (address base cell 1) ∧
  out (ar (ptr negativeSlot)) = m (address base cell 2) ∧
  out (ar (len negativeSlot)) = m (address base cell 3) ∧
  Outside (bank positiveSlot negativeSlot) m out

def storeBody (base pointer positiveSlot negativeSlot : ℕ) : Body :=
  Body.ofBlock (store base pointer positiveSlot negativeSlot) (by
    apply plain_raw
    simp [storeCode, Program.OracleFree])

end Memory

namespace Address

def body (slot destination : ℕ) : Body := Body.ofBlock (decode slot destination) (plain_decode slot destination)

end Address
end LinftySVP.WordRAM
