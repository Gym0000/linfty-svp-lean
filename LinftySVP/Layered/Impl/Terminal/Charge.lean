import LinftySVP.Layered.Impl.Terminal.Refused
import LinftySVP.Layered.Impl.Terminal.UpdateInvoke

/-! The operation counts of the concrete report subcalls and the physical
rational/vector work fit in the two fees charged by the frozen scan. -/

namespace LinftySVP.Layered.Main.Impl.Terminal
open Algorithm Model

noncomputable def updateCost (a : Input) (b : Candidate a.B) (v : Vec a.n) :=
  (8*(Request.update b v).payload.length+12) +
    ((enterOps+overhead a.n a.S+leaveOps)+(8*(2*a.n)+23))

theorem update_payload_length (a : Input) (b : Candidate a.B) (v : Vec a.n) :
    (Request.update b v).payload.length = 2+2*a.n*a.n+4*a.n := by
  simp only [Request.payload,List.length_append,List.length_cons,List.length_nil,vector_length,basis_length]
  ring

end LinftySVP.Layered.Main.Impl.Terminal
