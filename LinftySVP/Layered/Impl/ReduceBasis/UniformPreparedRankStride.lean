import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankKernels
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChild

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open MV.Layer (pointAt joinedAt target_path targetValue point index childArena)

/-- On the canonical rank arena the original pitch fits even the child's
local enum top. The caller may use this fact with a pitch-bounded enum. -/
theorem rankEnumPitchFits {m outer r : ℕ} (p : ℕ) (hr : r<outer) :
    let tb := Rank.workAt p m outer
    let cp := Layer.scratch tb m (r+1) (2^(r+1))
    2*outer≤UniformVEnumIn.enumTop m r cp := by
  intro tb cp
  have pos : 0<(2:ℕ)^outer := by positivity
  have small := Nat.mul_le_mul_right outer (by omega : 2≤2*2^outer)
  have store : 2*2^outer*outer≤tb := Nat.le_add_left ..
  have lead : tb≤cp := by dsimp [cp,Layer.scratch]; omega
  have tail : cp≤UniformVEnumIn.enumTop m r cp := by
    dsimp [UniformVEnumIn.enumTop,Enum.past,Enum.valuesBase,Enum.firstSlot]; omega
  exact small.trans (store.trans (lead.trans tail))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
