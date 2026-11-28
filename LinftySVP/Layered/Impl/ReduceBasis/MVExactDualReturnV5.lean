import LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectFramesV5
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

def transposeWrites (dst d : ℕ) := numericalBank ∪ Finset.Ico dst (dst+2*(d*d))

local macro "dual_bounds" : tactic => `(tactic|
  (simp only [transposeWrites,projectWrites,numericalBank,RegisterBounds.holes,basicWrites,Face.bankArea,
    SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
    Port.reg,SizePass.owned,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,show ctl=256 from rfl] at * <;> omega))

theorem transpose_raw {d} (A : Mat d d) (src dst : ℕ) (hs : 257<src) (hd : 257<dst)
    (gap : src+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ src) :
    PaidRule (code (SlideMatrices.transferCode false)) (transposeWrites dst d)
      [reg 160 d,reg 161 d,reg 164 src,reg 166 dst,SlideMemory.basis src A]
      [SlideMemory.basis dst A.transpose] (SlideTransfer.tableFee false d d) := by
  apply SlideInstall.keepPaid (SlideTransfer.paid A false src dst hd)
  · intro i h; dual_bounds
  · intro u h
    obtain ⟨r,c,s,t,a,_⟩ := h
    have cells := SlideTransfer.pairData A src u (SlideWire.toPairs A src u a)
    exact ⟨(scalar_holds ..).mp r,(scalar_holds ..).mp c,(scalar_holds ..).mp s,(scalar_holds ..).mp t,
      hs,hd,gap,cells.1,cells.2⟩
  · intro _ v _ _ out
    exact ⟨SlideWire.fromPairs _ _ _ (fun i j => out j i),trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
