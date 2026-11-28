import LinftySVP.Layered.Impl.ReduceBasis.GramContract
import LinftySVP.Layered.Impl.ReduceBasis.ArrayIntegers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def rounded : Text := .seq (dot 0 Gram.resCol (Gram.gsCol 18) Gram.ratioCell)
  (.seq (binary .div Gram.ratioCell (Gram.sqCell 18) Gram.ratioCell) (roundCell Gram.ratioCell Gram.ratioCell))

theorem rounded_run {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (v : Point m) (i : Fin d) (idx : h 18=some (i.val : ℤ))
    (rv : ∀ t, a.residual t=some (v t)) (gs : ∀ t, a.star i t=some (rationalGS a.basis i t))
    (sq : a.square i=some (gsSq a.basis i)) :
    Gram.DataRow (Gram.layout p m d hp bg) h rounded a
      {a with ratio := some ((roundingCoefficient a.basis v i : ℤ) : ℚ)} := by
  let l := Gram.layout p m d hp bg
  let x := v ⬝ᵥ rationalGS a.basis i
  let y := x/gsSq a.basis i
  let a₁ := {a with ratio := some x}
  let a₂ := {a with ratio := some y}
  let dotRun := dotPath (l := l) (a := a.grid) 0 s.n s.resView (s.starView idx) s.ratioAt
    v (rationalGS a.basis i) rv gs
  let divRun := binaryPath (l := l) (a := a₁.grid) .div s.ratioAt (s.sqAt idx) s.ratioAt
    (show a₁.ratio=some x from rfl) sq
  let roundRun := roundPath (l := l) (a := a₂.grid) s.ratioAt s.ratioAt y (show a₂.ratio=some y from rfl)
  have f : Row l h (dot 0 Gram.resCol (Gram.gsCol 18) Gram.ratioCell) a.grid a₁.grid := by
    simpa only [Gram.updateRatio] using dotRun
  have g : Row l h (binary .div Gram.ratioCell (Gram.sqCell 18) Gram.ratioCell) a₁.grid a₂.grid := by
    simpa only [Gram.updateRatio,Rational.Kind.value] using divRun
  have eq : round y=roundingCoefficient a.basis v i := by rw [roundingCoefficient,Gram.norm_dot]
  exact ⟨f.seq (g.seq (by simpa only [Gram.updateRatio,eq] using roundRun))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
