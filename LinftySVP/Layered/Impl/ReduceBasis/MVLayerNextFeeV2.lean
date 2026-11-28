import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChildBalanceV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerNext
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerFoldDebitV2

/-! One non-final layer step (`Layer.next`) at its actual count, along the
same run as `next_path`: the frozen VEnum work and the frozen insertion fold
work pay everything except the two width meters of the lower child (its
basis width at the parent pitch and the target's point width). Those two
terms, which are linear in `m` and polynomial in the widths, are the only
input the layer loop still has to fund from the layer's own threshold scan. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel

def childMeters {m r} (B : Mat m (r+1)) (i : ℕ) :=
  (29+5*m.size+5*r.size+(10+(34+5*C5.width (C5.initCols B))*r)*m)+pointTime m (pwidth (targetValue B i))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
