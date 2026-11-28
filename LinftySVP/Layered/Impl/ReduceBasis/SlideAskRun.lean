import LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepareFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
local notation "Bank" => SlideDescriptors.bank

def oracleArea {m d} {o : Oracle} (s : SlideOracle.Interface o) (a : Layout m d) :=
  Bank ∪ Finset.Ico a.rp (a.rp+5) ∪ Finset.Ico a.dst (a.dst+d) ∪
    Finset.Ico a.work (max (a.work+2*(m*d)) (s.area a.work m d).hi)
def area {m d} {o : Oracle} (s : SlideOracle.Interface o) (a : Layout m d) (os : ℕ) :=
  prepArea a ∪ oracleArea s a ∪ returnArea a.fp a.rp os



theorem record {m d} (B : Mat m d) (z : Coeff d) (x : Low) (fp rp dst ops old pk fee peak cnt os : ℕ) {v : Memory}
    (h : SlideMemory.Known (returned B z x fp rp dst ops old pk fee peak cnt os) v) :
    SlideDurable.Stored rp dst ⟨m,d,B,z,ops⟩ v ∧ MV.ConditionPort.readQuery v rp=⟨m,d,B,z,ops⟩ := by
  have read := (storedWords B z rp dst ops v).mp ((known_append _ _ _).mp h).2
  exact ⟨read,SlideDurable.read read⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
