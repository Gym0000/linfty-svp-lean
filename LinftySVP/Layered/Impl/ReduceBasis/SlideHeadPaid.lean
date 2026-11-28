import LinftySVP.Layered.Impl.ReduceBasis.SlideHead
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def stepFee (d : ℕ) := 5+(14+18*d)*d

theorem paid {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) :
    Paid code (area dst d) (Raw U z p zp dst)
      (fun v => ∀ i : Fin d, v (dst+i.val)=U.mulVec (first z) i) (stepFee d) := paidCore U z p zp dst

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
