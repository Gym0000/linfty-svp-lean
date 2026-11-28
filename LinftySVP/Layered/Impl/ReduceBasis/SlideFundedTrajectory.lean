import LinftySVP.Layered.Impl.ReduceBasis.SlideOneTourRun
import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTrajectory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

theorem tourBill {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (U : Change d) :
    let p := C5.primalSweep o B k U
    let q := C5.moveAt o B p.out 1 (d-k) true
    let w := width (C5.applyChange B p.out)+width (C5.applyChange B q.out)
    (C5.tour o B k U).work=p.work+q.work+arithmeticFee w := by
  rw [SlideTourFrame.model]
  simp only [Run.work,List.map_append,List.sum_append]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTrajectory
