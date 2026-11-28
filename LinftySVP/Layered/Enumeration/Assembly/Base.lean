import LinftySVP.Layered.Assembly.FinalMain
import LinftySVP.Layered.Enumeration.Obligations

/-! # The concrete base for the enumeration image

`mainBase` is the main theorem's `Main.Obligations` record, built from the now
unconditional C5 parts. Its program is the program of Theorem 1.1. The final
enumeration image takes `base := mainBase`. Physical rows are proved for an
arbitrary image and do not need this file; `resources` and assembly do.

`commonCost` is a public copy of the frozen private `Main.common_cost`: one
`(C, k)` bounds all six job kinds on all reached scales, the first half of
`ResourceBounds.basic_cover`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration

open Algorithm LinftySVP.Layered.Main

/-- The unconditional final parts of Theorem 1.1. -/
def mainParts : Main.Impl.ReduceBasis.MV.Exact.ExactFinalParts :=
  Main.Assembly.finalParts Main.Impl.ReduceBasis.MV.Exact.finalShortPhases Main.Assembly.dynAccessAll

/-- The main theorem's obligations record, used as the enumeration base. -/
def mainBase : Main.Obligations := (Main.Assembly.obligations_of_final mainParts).1

open private common_cost from LinftySVP.Layered.Main.Theorem in
/-- Uniform exponential-polynomial envelope for every reached job of any base. -/
theorem commonCost (O : Main.Obligations) : ∃ C k : ℕ, ∀ (a : Input) (ell : ℚ),
    ell ∈ scaleGrid a.B a.valid.1 → ∀ j : Job a, j.reached O.image.reduction a ell →
      j.fits O.image.reduction a (exponentialPolyBound C k a.n a.S) :=
  common_cost O

end LinftySVP.Layered.Enumeration
