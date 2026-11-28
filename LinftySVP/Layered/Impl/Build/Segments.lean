import LinftySVP.Layered.Impl.Build.PushKernel

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit

/-- Consecutive segments of the existing right-vector text. Segments can be
grouped for proof without changing the association of the installed code. -/
inductive Segments (w : Window) : List Text → Memory → Memory → ℕ → Prop
  | nil (m : Memory) : Segments w [] m m 0
  | cons {t ts m u v j k} : Steps w t m u j → Segments w ts u v k → Segments w (t::ts) m v (j+k)

theorem Segments.append {w xs ys m u z j k} (a : Segments w xs m u j) (b : Segments w ys u z k) :
    Segments w (xs++ys) m z (j+k) := by
  induction a with
  | nil => simpa using b
  | cons h _ ih => simpa only [List.cons_append,Nat.add_assoc] using Segments.cons h (ih b)

theorem Segments.steps {w ts m u k} (h : Segments w ts m u k) : Steps w (Controller.sequence ts) m u k := by
  induction h with
  | nil m => exact Steps.skip w m
  | cons h _ ih => exact h.seq ih

end LinftySVP.Layered.Main.Impl.Build.RightCore
