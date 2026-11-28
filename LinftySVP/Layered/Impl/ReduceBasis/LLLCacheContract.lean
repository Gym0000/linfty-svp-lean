import LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Model Kit ArrayKernel C5

private theorem stage_outside {m d} (B : Mat m d) (base : ℕ) (bg : Store) (k n : ℕ)
    (off : n<base ∨ base+7*(d-1)≤n) : stage B base bg k n=bg n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stage]; split
    · rename_i hk
      simp (disch := omega) [pack,putPair,Put,Function.update_apply,ite_eq_right,ih]
    · exact ih

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
