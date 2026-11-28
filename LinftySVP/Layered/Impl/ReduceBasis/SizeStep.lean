import LinftySVP.Layered.Impl.ReduceBasis.SizeLayout
import LinftySVP.Layered.Impl.ReduceBasis.SizeRounding
import LinftySVP.Layered.Impl.ReduceBasis.ArrayDescent

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def down : Descent := ⟨16,18,by decide⟩
def stepCode : Text := .seq rounded (.seq (copy Gram.ratioCell (coeffCell 18)) (Gram.axpy .basis 18))
def columnCode : Text := down.code stepCode

theorem Static.downEnv {p m d r h} (s : Static p m d r h) (n : ℕ) : Static p m d r (down.env h n) := by
  constructor
  · rcases s.toStatic with ⟨a,b,c,e,f,g,j,k,u,v,z⟩
    constructor <;> simp_all [down,Descent.env]
  all_goals simp [down,Descent.env,s.co,s.ch,s.out,s.threshold]

theorem Static.counter {p m d r h} (s : Static p m d r h) (c : Counter)
    (ic : 14 < c.index.val) (lc : 14 < c.left.val) (n j : ℕ) : Static p m d r (c.env h n j) := by
  have keep (i : Port) (iv : i.val≤14) : c.env h n j i=h i := by
    have e : i≠c.index := fun eq => by subst i; omega
    have f : i≠c.left := fun eq => by subst i; omega
    simp [Counter.env,e,f]
  exact ⟨s.toStatic.counter c (by omega) (by omega) n j,(keep 11 (by decide)).trans s.co,
    (keep 12 (by decide)).trans s.ch,(keep 13 (by decide)).trans s.out,(keep 14 (by decide)).trans s.threshold⟩

theorem step_run {p m d r h} (hp : 257 < p) (bg : Store) (s : Static p m d r h)
    (a : Gram.Data m d) (t : Tables m d) (v : Point m) (i : Fin d) (idx : h 18=some (i.val : ℤ))
    (free : Gram.Free Gram.rows h) (rv : ∀ j, a.residual j=some (v j))
    (gs : ∀ j, a.star i j=some (rationalGS a.basis i j)) (sq : a.square i=some (gsSq a.basis i))
    (unused : a.ratio=none ∧ a.product=none) :
    let z := roundingCoefficient a.basis v i
    let v' := v-(z : ℚ) • col a.basis i
    Nonempty (Row (layout p m d hp bg) h stepCode (image a t)
      (image {a with residual := fun j => some (v' j)} {t with coeff := Function.update t.coeff i (some (z : ℚ))})) := by
  intro z v'
  let l := layout p m d hp bg
  let b := {a with ratio := some (z : ℚ)}
  let t' := {t with coeff := Function.update t.coeff i (some (z : ℚ))}
  let first := liftGram bg t (fun extra => rounded_run hp extra s.toStatic a v i idx rv gs sq)
  have fromRatio : AtCell l h Gram.ratioCell (.inl .ratio) :=
    (s.toStatic.ratioAt (hp := hp) (bg := fun _ => none)).left (extra p m d hp bg) (separated hp bg)
  let store := copyPath (a := image b t) fromRatio (s.coeffAt idx) (q := (z : ℚ)) rfl
  have stored : Row l h (copy Gram.ratioCell (coeffCell 18)) (image b t) (image b t') := by
    simpa only [updateCoeff] using store
  let adjust := liftGram bg t' (fun extra => Gram.axpy_run (hp := hp) (bg := extra) s.toStatic b .basis i 18
    (by decide) idx free v (col a.basis i) (z : ℚ) rv (fun _ => rfl) rfl unused.2)
  refine ⟨(first.seq (stored.seq adjust)).weaken ?_⟩
  apply Gram.grid_le
  intro k x hx; rcases k with k|k
  · cases k <;> simp_all [image,Gram.Data.grid,b,v',Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  · exact hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
