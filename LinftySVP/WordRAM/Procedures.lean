import LinftySVP.WordRAM.Calls
import LinftySVP.WordRAM.Plain
import LinftySVP.WordRAM.Resources

/-! # Public signed multiword procedures

Clients use the fixed `body`, its `procedure` and `result` theorem. All machine
positions, digit-loop invariants and instruction lookups are encapsulated here.
The retained input environment and its source width are the client contract.
-/

noncomputable section

namespace LinftySVP.WordRAM.Signed

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def Operation.body (op : Operation) : Body := Body.ofBlock op.block (plain_signed_operation op)

end LinftySVP.WordRAM.Signed
