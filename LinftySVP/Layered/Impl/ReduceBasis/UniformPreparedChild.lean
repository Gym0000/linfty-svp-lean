import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork
import LinftySVP.Layered.Impl.ReduceBasis.MVResidual
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChild

/-! This module defines `EnumUniform`, the execution budget required of the
enumeration child in a layer step. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedChild
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick UniformPreparedLayerParts
open MV.Layer (Frame index targetRegs targetValue pointAt scratch childParts childRegs childHeap)
set_option linter.unusedSimpArgs false

/-- Uniform budget of `Enum.body` on its priced entry, proved by `UniformVEnum.enumUniform`. -/
def EnumUniform : Prop := ∀ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk : ℕ),
  Walk.Arrangement B V p s tp vp zp (zp+d) →
  ∃ D : Finset ℕ, Fragment Enum.body D
    (fun a => Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ) ∧ Ledger a ops pk) (fun _ => True)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedChild
