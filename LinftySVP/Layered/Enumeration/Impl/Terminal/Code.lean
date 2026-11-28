import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Layered.Impl.Terminal.Program

/-! Terminal texts for the six-word enumeration packet. -/

namespace LinftySVP.Layered.Enumeration.Impl.Terminal

open Algorithm Structured Main Main.Model Main.Impl.Kit
open Main.Impl.Terminal.Machine

/-- Register 231 points to the first descriptor word even after a child overwrote cell 257. -/
def locateHandle : Ops :=
  [.load 231 0, .add 231 0 231, .const 230 5, .sub 231 231 230]

/-- The six registers are disjoint from the copying routine and the old result header. -/
def handleRegs : List (Fin 256) := [232, 233, 234, 235, 236, 237]

/-- Copy between consecutive memory words at register 231 and a fixed register list. -/
def transferHandle (read : Bool) : List (Fin 256) → Text
  | [] => .skip
  | r :: rs => .seq (block [if read then .load r 231 else .store 231 r, .add 231 231 229])
      (transferHandle read rs)

def saveHandle : Text := .seq (block (locateHandle ++ [.const 229 1])) (transferHandle true handleRegs)

/-- The old outgoing packet is already materialized. Its break is the append address. -/
def appendHeader (base : Fin 256) : Ops :=
  [.const 229 1, .const 230 6, .load 231 1, .load 228 base, .add 228 228 230,
   .store base 228, .add 228 231 230, .store 1 228]

def appendHandle (base : Fin 256) : Text :=
  .seq (block (appendHeader base)) (transferHandle false handleRegs)

/-- A full search overhead covers the C10 difference calculation per occurrence.
The extra factor ten leaves room for both packet copies, transfers and call instructions. -/
def need : Need := fun _ => ⟨10^61, 128⟩

end LinftySVP.Layered.Enumeration.Impl.Terminal
