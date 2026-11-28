import LinftySVP.Layered.Impl.ReduceBasis.SlideCount
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideBudget

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCopy
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def stepFee (n : ℕ) := 5+10*n

theorem paid {n} (x : Fin n → ℤ) (src dst : ℕ) :
    Paid code (area dst n) (Input x src dst) (fun v => ∀ i, v (dst+i.val)=x i) (stepFee n) := paidCore x src dst

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCopy
