import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerNextV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerDoneV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedThresholdV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Layers
open Algorithm Structured Kit C5 ArrayKernel MV
set_option linter.unusedSimpArgs false

structure Model (r : ℕ) where
  index : ℕ
  table : Table (r+1)
  ops : ℕ
  peak : ℕ

def test {m r} (B : Mat m (r+1)) (st : Model r) := C5.layerDone B st.table (Layer.lowerValue B st.index)
def after {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (k : ℕ) (st : Model r) : Model r :=
  let q := test B st
  let en := Layer.neighborResult B V st.index
  let ins := Layer.inserted B V st.index st.table
  ⟨st.index+1,ins.out,(st.ops+q.localOps)+en.localOps+ins.localOps+Walk.lastFee k,
    max (max (max st.peak q.peak) en.peak) ins.peak⟩

structure Ready {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n k : ℕ) (st : Model r) (a : Memory) : Prop where
  frame : Layer.Frame B V p s vp tb n a
  table : Slots.At st.table tb a
  size : st.table.size=n
  index : a Layer.index.val=(st.index:ℤ)
  fuel : a Layer.remaining.val=(k:ℤ)
  target : a MV.target.val=0
  cash : Ledger a st.ops st.peak

theorem Ready.control {m r B V p s vp tb n k st a} (h : @Ready m r B V p s vp tb n k st a) :
    Ready B V p s vp tb n k st (a.update ctl 1) := by
  have f : SameOutside {ctl} a (a.update ctl 1) := (SameOutside.refl _ _).update (by decide : ctl∈({ctl}:Finset ℕ)) 1
  exact ⟨h.frame.keep (H:=∅) (f.mono Finset.subset_union_left) (by decide) (by simp) (by decide),h.table.keep f (by decide),
    h.size,(f _ (by decide)).trans h.index,(f _ (by decide)).trans h.fuel,(f _ (by decide)).trans h.target,h.cash.keep f (by decide) (by decide)⟩

noncomputable def iterationWords {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (k : ℕ) (st : Model r) :=
  let q := test B st
  max (thresholdBudget B st.index).width (max (doneWords B (Layer.lowerValue B st.index) st.table st.ops st.peak)
    (if q.out then 1 else layerNextWords B V st.index k st.table (st.ops+q.localOps) (max st.peak q.peak)))

noncomputable def iterationSteps {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n k : ℕ) (st : Model r) :=
  let q := test B st
  (thresholdBudget B st.index).steps+(doneSteps B (Layer.lowerValue B st.index) st.table st.ops st.peak+
    (if q.out then 2 else 3+layerNextSteps B V p s vp tb n st.index st.table (st.ops+q.localOps) (max st.peak q.peak)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Layers
