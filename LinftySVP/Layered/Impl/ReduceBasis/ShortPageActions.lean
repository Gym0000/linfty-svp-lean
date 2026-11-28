import LinftySVP.Layered.Impl.ReduceBasis.ShortPageArithmetic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (Action At number)

/-- This finite symbolic check follows initialized frame fields through the
actual actions. In particular it checks products before a following add. -/
def ActionBound (T : ℕ) : Action → Store → Prop
  | .skip,_ => True
  | .literal i n,_ => i < 96 ∧ n ≤ T
  | .copy i j,h => i < 96 ∧ j < 96 ∧ number h j ≤ T
  | .binary k i a b,h => i < 96 ∧ a < 96 ∧ b < 96 ∧ number h a ≤ T ∧
      number h b ≤ T ∧ k.natValue (number h a) (number h b) ≤ T
  | .seq a b,h => ActionBound T a h ∧ ActionBound T b (a.eval h)

theorem action {T X fp : ℕ} (a : Action) (h : Store) (high : 257 < fp)
    (room : fp+96 ≤ T) (addr : T.size ≤ X) (ready : a.ready h)
    (bound : ActionBound T a h) : Access T X a.text (At fp h) := by
  induction a generalizing h with
  | skip => exact Access.skip T X _
  | literal i n => exact set i n high room bound.1 bound.2 addr
  | copy i j => exact move i j _ high room bound.1 bound.2.1 ready.2 bound.2.2 addr
  | binary k i a b =>
    exact binary k i a b _ _ high room bound.1 bound.2.1 bound.2.2.1
      ready.2.1 ready.2.2 bound.2.2.2.1 bound.2.2.2.2.1 bound.2.2.2.2.2 addr
  | seq a b ia ib =>
    exact (ia h ready.1 bound.1).seq (a.run fp high h ready.1)
      (ib (a.eval h) ready.2 bound.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
