import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileNormalizeTrace
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileRegister
import LinftySVP.WordRAM.Imported.FastersvpLean.GDD26.LibWordSizeSimCompileSize

/-! A complete low-slice trace for nonempty input, including normalization. -/
noncomputable section
namespace FasterSVP.GDD26.WordRAM.LibWordSize.Compile
open Compose FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine Block

theorem digits_take {r vp : ℕ} {xs : List Bool} {M : Memory}
    (hd : DigitsAt r xs vp M) (n : ℕ) : DigitsAt r (xs.take n) vp M := by
  intro i hi
  have hi' : i < xs.length := (by simpa only [List.length_take] using hi : i < min n xs.length).trans_le
    (Nat.min_le_right _ _)
  simpa only [List.getElem_take] using hd i hi'

theorem digits_normalize {r vp : ℕ} {xs : List Bool} {M : Memory}
    (hd : DigitsAt r xs vp M) : DigitsAt r (normalizeDigits xs) vp M := by
  rw [normalize_prefix]
  exact digits_take hd _

end FasterSVP.GDD26.WordRAM.LibWordSize.Compile
