import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankWords
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared

/-- The same resources used by the real prepared endpoint satisfy the
intrinsic law consumed by the reserve children. -/
theorem preparedWordLaw₂ : MV.Exact.ReservePreparedWordLaw preparedResources₂ :=
  fun B ad => preparedWords₂_le B ad

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
