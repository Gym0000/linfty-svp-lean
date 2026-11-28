import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrontAccountV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

theorem opening_from_query_fee {m d} (B : Mat m d) :
    199+SlideLLL.wrapperFee m d ≤ arithmeticFee (width B+zwidth (exactMV B).out) := by
  let W := width B+zwidth (exactMV B).out
  have h₀ : m ≤ width B := by unfold C5.width; omega
  have h₁ : d ≤ width B := by unfold C5.width; omega
  have hm : m ≤ W := by dsimp [W]; omega
  have hd : d ≤ W := by dsimp [W]; omega
  change 199+SlideLLL.wrapperFee m d ≤ arithmeticFee W
  calc
    _ ≤ 199+SlideLLL.wrapperFee W W := by unfold SlideLLL.wrapperFee SlideFrameCopy.copyFee; gcongr
    _ ≤ _ := by unfold SlideLLL.wrapperFee SlideFrameCopy.copyFee arithmeticFee; ring_nf; omega

def lastInputDebit {m d} (B : Mat m d) (j : ℕ) :=
  if j+1=d then inputFee B (conditioner B).out else 0

theorem sum_last_input {m d} (B : Mat m d) (hd : 0<d) :
    (∑ j ∈ Finset.range d, lastInputDebit B j)=inputFee B (conditioner B).out := by
  have same (j : ℕ) : lastInputDebit B j = if d-1=j then inputFee B (conditioner B).out else 0 := by
    unfold lastInputDebit
    by_cases h : j+1=d <;> simp [h,show (d-1=j) ↔ (j+1=d) by omega]
  simp only [same,Finset.sum_ite_eq,Finset.mem_range,show d-1<d by omega,ite_true]

def visitCharge {m d} (B : Mat m d) (j : ℕ) (fee : ℕ) :=
  fee+64+63*(childRun (visitDual B j)).calls.length+lastInputDebit B j

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
