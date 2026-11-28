import LinftySVP.Layered.Impl.Parameters.Dimensions
import LinftySVP.Layered.Impl.Parameters.InverseMatrix
import LinftySVP.Layered.Impl.Parameters.EndpointCode
import LinftySVP.Layered.Impl.Parameters.GridCode
import LinftySVP.Layered.Impl.Parameters.PacketCode

/-! The fixed C1 text. Only the original matrix packet and its window are read
at entry. All computation, including the first rejected scale and the final
break, takes place inside this expression. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters

def code : Text := .seq InverseMatrix.code (.seq Endpoints.code (.seq Dimensions.code
  (.seq Packet.beginOutput (.seq Grid.code (Layered.block Packet.finish)))))

theorem text_eq (s : Image) (part : s.part .parameters = code) : s.text .parameters = code := part

end LinftySVP.Layered.Main.Impl.Parameters
