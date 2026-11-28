import LinftySVP.Layered.Impl.ReduceBasis.SizeStep
import LinftySVP.Layered.Impl.ReduceBasis.SizeEquations

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

theorem descentPath {p m d r h} (hp : 257 < p) (bg : Store) (s : Static p m d r h)
    (free : Gram.Free Gram.rows h) (n : ℕ) (dim : n≤d) (a : Gram.Data m d) (t : Tables m d)
    (v : Point m) (rv : ∀ j, a.residual j=some (v j))
    (gs : ∀ i : Fin d, i.val<n → ∀ j, a.star i j=some (rationalGS a.basis i j))
    (sq : ∀ i : Fin d, i.val<n → a.square i=some (gsSq a.basis i))
    (unused : a.ratio=none ∧ a.product=none) :
    let l := layout p m d hp bg
    Nonempty (Path (down.loop stepCode) (l.store (down.env h n) (image a t))
      (l.store (down.env h 0) (image {a with residual := fun j => some (remainder a.basis n dim v j)}
        {t with coeff := recorded a.basis n dim v t.coeff}))) := by
  let l := layout p m d hp bg
  induction n generalizing a t v with
  | zero =>
    have hv : (fun j => some (v j))=a.residual := funext (fun j => (rv j).symm)
    simpa only [remainder_zero,recorded_zero,hv] using down.done l h (image a t) stepCode
  | succ k ih =>
    let i : Fin d := ⟨k,dim⟩
    let z := roundingCoefficient a.basis v i
    let v' := v-(z : ℚ) • col a.basis i
    let b := {a with residual := fun j => some (v' j)}
    let t' := {t with coeff := Function.update t.coeff i (some (z : ℚ))}
    have ix : down.env h k 18=some (i.val : ℤ) := by simp [down,Descent.env,i]
    have free' : Gram.Free Gram.rows (down.env h k) := by
      simpa [Gram.Free,Gram.rows,down,Descent.env] using free
    obtain ⟨step⟩ := step_run hp bg (s.downEnv k) a t v i ix free' rv (gs i (by dsimp [i]; omega))
      (sq i (by dsimp [i]; omega)) unused
    obtain ⟨rest⟩ := ih (by omega) b t' v' (fun _ => rfl)
      (fun j lt => gs j (by omega)) (fun j lt => sq j (by omega)) unused
    obtain ⟨whole⟩ := down.more l k step rest
    have rem := remainder_step a.basis i v
    have coeff := recorded_step a.basis i v t.coeff
    dsimp only at rem coeff
    change remainder a.basis (k+1) dim v=remainder a.basis k (by omega) v' at rem
    change recorded a.basis (k+1) dim v t.coeff=recorded a.basis k (by omega) v' t'.coeff at coeff
    rw [rem,coeff]
    exact ⟨whole⟩

/-- The suffix of the coefficient array at indices at least n is untouched.
With a zero-filled array the returned cells are all d exact coefficients. -/
theorem coefficients_run {p m d r h} (hp : 257 < p) (bg : Store) (s : Static p m d r h)
    (free : Gram.Free Gram.rows h) (n : ℕ) (dim : n≤d) (len : h 16=some (n : ℤ)) (fresh : h 18=none)
    (a : Gram.Data m d) (t : Tables m d) (v : Point m)
    (rv : ∀ j, a.residual j=some (v j))
    (gs : ∀ i : Fin d, i.val<n → ∀ j, a.star i j=some (rationalGS a.basis i j))
    (sq : ∀ i : Fin d, i.val<n → a.square i=some (gsSq a.basis i))
    (unused : a.ratio=none ∧ a.product=none) :
    Nonempty (Row (layout p m d hp bg) h columnCode (image a t)
      (image {a with residual := fun j => some (remainder a.basis n dim v j)}
        {t with coeff := recorded a.basis n dim v t.coeff})) := by
  obtain ⟨loop⟩ := descentPath hp bg s free n dim a t v rv gs sq unused
  exact down.close (layout p m d hp bg) n len fresh loop

theorem recorded_from_zero {m d} (B : Mat m d) (n : ℕ) (dim : n≤d) (v : Point m) :
    recorded B n dim v (fun _ => some 0)=fun i => some ((reductionCoefficients B n dim v i : ℤ) : ℚ) := by
  funext i; by_cases little : i.val<n
  · simp [recorded,little]
  · have zero := (reductionCoefficients_spec B n dim v).1 i (by omega)
    simp [recorded,little,zero]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
