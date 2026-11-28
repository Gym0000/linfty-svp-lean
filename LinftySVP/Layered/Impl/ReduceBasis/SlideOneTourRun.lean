import LinftySVP.Layered.Impl.ReduceBasis.SlideOneTourCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideInner (loopFp loopWork)

private theorem either {t D P Q f} (P₀ P₁ : Memory → Prop)
    (pick : ∀ u, P u → P₀ u ∨ P₁ u) (left : Paid t D P₀ Q f) (right : Paid t D P₁ Q f) : Paid t D P Q f := by
  obtain ⟨a,first⟩ := left; obtain ⟨b,last⟩ := right
  exact ⟨a.join b,fun w ok u h => (pick u h).elim (first w (Budget.fits_join.mp ok).1 u) (last w (Budget.fits_join.mp ok).2 u)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOneTour
