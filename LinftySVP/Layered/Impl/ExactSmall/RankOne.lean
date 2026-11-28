import LinftySVP.Layered.Impl.ExactSmall.Install

/-! In rank one the concrete C5 LLL pass keeps the single input column,
including its sign. This gives a closed instance of the packet-to-packet
row and also supplies the base case of a shared general-rank LLL routine. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.RankOne
open Algorithm Structured Kit Model C5 Preprocessing

private theorem sizeChange (B : Mat 1 1) : sizeReductionChange B 0 = 1 := by
  have z : Matrix.of (fun i j : Fin 1 => suffixCorrections B 0 j i) = (0 : Change 1) := by
    ext i j
    exact suffixCorrections_supported B 0 j i (by have := i.isLt; have := j.isLt; omega)
  rw [sizeReductionChange,z,sub_zero]

private theorem noSwap (B : Mat 1 1) : badPair B = none := by
  rfl

end LinftySVP.Layered.Main.Impl.ExactSmall.RankOne
