import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileArithmetic
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimValues
import FastersvpLean.GDD26.ComposeCopyProof
import FastersvpLean.GDD26.ComposeBase
import FastersvpLean.GDD26.EncodingLemmas

/-! Static length bounds; no normalization of concrete generated programs. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Block

@[simp] theorem set_length (d v : ℕ) : (set d v).length = 2 := rfl
@[simp] theorem mov_length (d a : ℕ) : (mov d a).length = 2 := rfl
@[simp] theorem inc_length (d : ℕ) : (inc d).length = 2 := rfl
@[simp] theorem store_length (p lane v : ℕ) : (store p lane v).length = 2 := rfl

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
