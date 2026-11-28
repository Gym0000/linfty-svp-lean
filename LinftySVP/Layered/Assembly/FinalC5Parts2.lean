import LinftySVP.Layered.Assembly.FinalC5Parts
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageComplete

/-! Final glue, second form: the per-tour page execution follows from the size
package (`ShortPage.tourResources_of_package`), so the only C5 parameters left are
the exact provider and its size package. -/
namespace LinftySVP.Layered.Main.Assembly
open Algorithm Structured Model Impl Kit
open Impl.ReduceBasis

/-- The C5 parameters left after that step: the exact provider
`reserved_exact r runs` and its size package on admissible inputs. -/
structure C5OpenParts₂ where
  r : MV.Exact.Reservations
  runs : MV.Exact.ReservedRuns r
  cells : ℕ → ℕ → ℕ → ℕ
  words : ℕ → ℕ → ℕ → ℕ
  physical : ShortPage.Physical (MV.Exact.reserved_exact r runs) cells words
  poly : ShortPage.ChildPolynomial cells words

def C5OpenParts₂.toParts (P : C5OpenParts₂) : C5OpenParts :=
  ⟨P.r, P.runs, P.cells, P.words, P.physical, P.poly, ShortPage.tourResources_of_package P.physical P.poly⟩

theorem main_of_parts₂ (P : C5OpenParts₂) :
    InfinitySVPSpec (programOfC5 Impl.ReduceBasis.reduceBasis) :=
  main_of_parts P.toParts

end LinftySVP.Layered.Main.Assembly
