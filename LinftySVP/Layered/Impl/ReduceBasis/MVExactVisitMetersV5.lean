import LinftySVP.Layered.Impl.ReduceBasis.MVExactFeeFramesV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactIterationAllocV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

def firstMeters {m d} (B : Mat m d) (U : Change d) (p fp cur r : ℕ) : List Meter :=
  let a := iterationPlanes cur m d r
  let C := applyChange B U
  let P := C5.block C 0 r
  [.matrix 0 1 2 p B,.matrix 0 1 18 a.basis C,.matrix 0 55 19 a.projected P,
    .matrix 0 55 20 a.dual (reverseDual P),.matrix 1 1 10 (fp+96) (SlideWire.changeGrid U)]
def firstWidth {m d} (B : Mat m d) (U : Change d) (r : ℕ) :=
  let C := applyChange B U
  let P := C5.block C 0 r
  width B+width C+width P+width (reverseDual P)+width (intMatrixRat U)

def secondMeters {m r} (Y : Mat m r) (W X : Change r) (a : IterationPlanes) : List Meter :=
  [.matrix 0 55 24 a.lifted Y,.matrix 55 55 22 a.install (SlideWire.changeGrid W),
    .matrix 55 55 23 a.returned (SlideWire.changeGrid X)]
def secondWidth {m r} (Y : Mat m r) (W X : Change r) :=
  width Y+width (intMatrixRat W)+width (intMatrixRat X)

def firstFeeText := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideCalls.basisSize 0 1 18,SlideCalls.basisSize 0 55 19,
  SlideCalls.basisSize 0 55 20,SlideCalls.basisSize 1 1 10]
def secondFeeText := SlideCalls.fee [SlideCalls.basisSize 0 55 24,SlideCalls.basisSize 55 55 22,SlideCalls.basisSize 55 55 23]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
