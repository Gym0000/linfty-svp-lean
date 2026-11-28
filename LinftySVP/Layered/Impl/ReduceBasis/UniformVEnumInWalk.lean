import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFaceScale
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumWalk

/-! Explicit-window (`FragW`) execution of `Walk.body`, including `beforeFace`,
`faceParts`, `billParts`, `again`, `iteration`, and the `whilePos` loop. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option linter.unusedSimpArgs false

private theorem borrow_room {vp d n ptr zp T : ℕ} {a : Memory}
    (hb : Face.Borrow vp d n a) (hp : a Face.winner.val = (ptr : ℤ))
    (fac : vp + n * d ≤ zp) (zpT : zp ≤ T) : ptr = 0 ∨ ptr + d ≤ T := by
  rcases hb with h0 | ⟨idx, hptr⟩
  · left; omega
  · right
    have eq : ptr = vp + idx.val * d := by exact_mod_cast hp.symm.trans hptr
    have span : idx.val * d + d ≤ n * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d idx.isLt
    omega

/-! ### `Walk.beforeFace` and `Walk.faceParts` -/

/-! ### `Walk.billParts` -/

/-! ### `Walk.again`, `Walk.iteration`, `whilePos`, and `Walk.body` -/

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
