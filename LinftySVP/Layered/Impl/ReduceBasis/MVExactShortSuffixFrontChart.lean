import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSuffixRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
open Algorithm Structured Kit ArrayKernel PointerChart

private def program := fragment ctl (lowered front) 0
private def candidate : PointerChart.Tree := eval% (let a := infer program initial; PointerChart.pack a a.size.size 0 1)
def frontTable := candidate.read

private theorem checked : VisitAccess.verifyRows (PointerChart.guarded frontTable) 0 program=true := by decide +kernel

theorem frontChecked {fp u w v k} (high : 257<fp) (entry : Row.Holds fp initial u) (st : Steps w front u v k) :
    PlacedFixed front u k ∧ Row.Holds fp (frontTable (lowered front).size) v :=
  tableRun high (by decide +kernel) checked (show Row.Holds fp (frontTable 0) u from entry) st

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Suffix
