import LinftySVP.Layered.Impl.ReduceBasis.ArrayBanks
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame
import LinftySVP.Layered.Impl.ReduceBasis.BadPair
import LinftySVP.Layered.Impl.ReduceBasis.Coefficient
import LinftySVP.Layered.Impl.ReduceBasis.Parity

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Model Kit

structure Covers {K} (D : Finset ℕ) (l : Layout K) : Prop where
  field : ∀ f, l.physical f ∈ D
  scratch : temps ⊆ D

variable {K : Type} {D : Finset ℕ} {l : Layout K} {t : Text} {h : Headers} {a b : Grid K}

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
