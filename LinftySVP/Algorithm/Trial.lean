import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.Specification
import LinftySVP.Lattice.Basic

/-!
# Initial legal candidate and a persistent input/candidate invariant

The initial candidate is a *column descriptor*, not an uncharged rational
decoder. Tag zero in cell 1 selects the first column of the retained input.
A positive tag selects an explicitly stored tagged vector buffer. Thus an
interrupted trial need not overwrite a vector buffer one bit at a time.
Committing a prepared candidate is one real RAM instruction.

The fixed bootstrap saves cells 1--31 outside the input before reusing that
register bank. Cell 31 retains the input length. The saved input is a scattered
view of the original frozen encoding; it is not a second encoding or a free
copy operation. Output serialization to the public cell-zero ABI is separate.
-/

noncomputable section

namespace LinftySVP.Algorithm.Trial

open Structured FasterSVP.GDD26

def firstColumn {n : ℕ} (B : RationalBasis n) (hn : 1 ≤ n) : Fin n → ℚ :=
  fun i => B i ⟨0, by omega⟩

end LinftySVP.Algorithm.Trial

namespace LinftySVP.Algorithm.Trial.Column

open Structured FasterSVP.GDD26

end LinftySVP.Algorithm.Trial.Column

namespace LinftySVP.Algorithm.Trial.Column

open Structured FasterSVP.GDD26

end LinftySVP.Algorithm.Trial.Column

namespace LinftySVP.Algorithm.Trial.Column

open Structured FasterSVP.GDD26

end LinftySVP.Algorithm.Trial.Column

namespace LinftySVP.Algorithm.Trial.Column

open Structured FasterSVP.GDD26

end LinftySVP.Algorithm.Trial.Column

namespace LinftySVP.Algorithm.Trial.Column

open Structured FasterSVP.GDD26

end LinftySVP.Algorithm.Trial.Column
