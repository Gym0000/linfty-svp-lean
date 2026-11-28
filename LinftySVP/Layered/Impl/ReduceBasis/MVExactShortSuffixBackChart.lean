import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
open Algorithm Structured Kit ArrayKernel PointerChart

def backEntry : Row :=
  [(8,PointerChart.frame 0),(146,⟨.nonneg,.any,true⟩)] ++
  [7,258,262].map (fun r => (r,⟨.positive,.any,false⟩)) ++
  [3,4,5,259,267,271,275,276,277,309].map (fun r => (r,⟨.scratch,.any,false⟩))

private def program := fragment ctl (lowered back) 0
private def candidate : PointerChart.Tree := eval% (let a := PointerChart.infer program backEntry; PointerChart.pack a a.size.size 0 1)
def backTable := candidate.read

theorem backChecked : VisitAccess.verifyRows (PointerChart.guarded backTable) 0 program=true := by decide +kernel
theorem backStart : backTable 0=backEntry := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
