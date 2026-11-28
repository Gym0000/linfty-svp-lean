import LinftySVP.Layered.Impl.ReduceBasis.GramAxpy
import LinftySVP.Layered.Impl.ReduceBasis.GramEquations

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def coefficient : Text :=
  .seq (dot 0 (basisCol 16) (gsCol 18) ratioCell) (binary .div ratioCell (sqCell 18) ratioCell)

def correction : Text := .seq coefficient (axpy .star 18)
def projection (counter : Counter) : Text := .seq (initVector 16) (counter.code correction)

variable {bg : Store} {p m d : ℕ} {hp : 257 < p} {h : Headers}
local notation "L" => layout p m d hp bg

theorem coefficient_run (s : Static p m d h) (a : Data m d) (j i : Fin d)
    (hj : h 16=some (j.val : ℤ)) (hi : h 18=some (i.val : ℤ))
    (gs : ∀ r, a.star i r=some (rationalGS a.basis i r)) (sq : a.square i=some (gsSq a.basis i)) :
    DataRow L h coefficient a
      {a with ratio := some ((col a.basis j ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i)} := by
  let x := col a.basis j ⬝ᵥ rationalGS a.basis i
  let mid := {a with ratio := some x}
  let fd := dotPath (a := a.grid) 0 s.n (s.basisView (hp := hp) (bg := bg) hj) (s.starView hi) s.ratioAt
    (col a.basis j) (rationalGS a.basis i) (fun _ => rfl) gs
  have f : Row L h (dot 0 (basisCol 16) (gsCol 18) ratioCell) a.grid mid.grid := by simpa only [updateRatio] using fd
  let div := binaryPath (l := L) (a := mid.grid) .div s.ratioAt (s.sqAt hi) s.ratioAt
    (show mid.ratio=some x from rfl) sq
  exact ⟨f.seq (by simpa only [updateRatio,Rational.Kind.value] using div)⟩

/-- Consume only the initialized GS prefix. The matrix column in port 16
is read afresh for every projection coefficient. Zero squared lengths use
the rational division kernel's total convention. -/
theorem projection_run (s : Static p m d h) (a : Data m d) (j : Fin d) (n : ℕ) (le : n≤d)
    (c : Counter) (ci : c.index=18) (cl : c.left=19)
    (len : h c.length=some (n : ℤ)) (hj : h 16=some (j.val : ℤ)) (fc : Free c h)
    (fr : Free rows h) (unused : a.ratio=none ∧ a.product=none)
    (gs : ∀ i : Fin d, i.val<n → ∀ r, a.star i r=some (rationalGS a.basis i r))
    (sq : ∀ i : Fin d, i.val<n → a.square i=some (gsSq a.basis i)) :
    DataRow L h (projection c) a {a with residual := fun r => some (projectedPrefix a.basis (col a.basis j) n r)} := by
  let v := col a.basis j
  let state (k : ℕ) : Data m d := {a with residual := fun r => some (projectedPrefix a.basis v k r)}
  obtain ⟨init⟩ := initVector_run (hp := hp) (bg := bg) s a j 16 (by decide) hj fr
  have start : Row L h (initVector 16) a.grid (state 0).grid := by simpa [state,v,col] using init
  suffices loop : Nonempty (Row L h (c.code correction) (state 0).grid (state n).grid) from
    ⟨start.seq (Classical.choice loop)⟩
  apply c.run L h (fun k => (state k).grid) n correction len fc.1 fc.2
  intro e
  let i : Fin d := e.castLE le
  have lt : i.val<n := e.isLt
  have st := s.counter c (by rw [ci]; decide) (by rw [cl]; decide) n e.val
  let now := state e.val
  let hh := c.env h n e.val
  have jv : hh 16=some (j.val : ℤ) := by simp [hh,Counter.env,ci,cl,hj]
  have iv : hh 18=some (i.val : ℤ) := by simp [hh,Counter.env,ci,cl,i]
  have free : Free rows hh := by
    obtain ⟨f,g⟩ := fr; simpa [Free,rows,hh,Counter.env,ci,cl] using And.intro f g
  obtain ⟨factor⟩ := coefficient_run (hp := hp) (bg := bg) st now j i jv iv (gs i lt) (sq i lt)
  let q := (v ⬝ᵥ rationalGS a.basis i)/gsSq a.basis i
  let mid := {now with ratio := some q}
  obtain ⟨adjust⟩ := axpy_run (hp := hp) (bg := bg) st mid .star i 18 (by decide) iv free
    (projectedPrefix a.basis v e.val) (rationalGS a.basis i) q (fun _ => rfl) (gs i lt) rfl unused.2
  refine ⟨(factor.seq adjust).weaken ?_⟩
  apply grid_le
  intro k z hz
  cases k <;> simp_all [Data.grid,state,now,mid,q,projected_succ a.basis v i,show e.val=i.val from rfl]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
