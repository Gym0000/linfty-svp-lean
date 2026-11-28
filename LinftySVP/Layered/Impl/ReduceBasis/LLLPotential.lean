import LinftySVP.Layered.Impl.ReduceBasis.LLLDenominator
import LinftySVP.Layered.Impl.ReduceBasis.LLLScale
import LinftySVP.Layered.Impl.ReduceBasis.ArrayIntegers

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def partialPotential {m d} (D : ℕ) (B : Mat m d) (k : ℕ) :=
  ∏ j ∈ range d k, prefixVolume D B (j.val+1)

private theorem vol (D : ℕ) {m d} (B : Mat m d) (k : ℕ) :
    prefixVolume D B k=∏ i ∈ range d k, (D : ℚ)^2*gsSq B i := by
  simp [prefixVolume,range,Finset.prod_filter]
@[simp] theorem vol_zero (D : ℕ) {m d} (B : Mat m d) : prefixVolume D B 0=1 := by simp [vol]
@[simp] theorem pot_zero (D : ℕ) {m d} (B : Mat m d) : partialPotential D B 0=1 := by simp [partialPotential]
@[simp] theorem pot_full (D : ℕ) {m d} (B : Mat m d) : partialPotential D B d=lllPotential D B := by
  simp [partialPotential,lllPotential]
theorem vol_step {m d} (D : ℕ) (B : Mat m d) (j : Fin d) :
    prefixVolume D B (j.val+1)=(prefixVolume D B j.val*gsSq B j)*((D : ℚ)*(D : ℚ)) := by
  rw [vol,range_succ,Finset.prod_insert (by simp [range]),vol]; ring
theorem pot_step {m d} (D : ℕ) (B : Mat m d) (j : Fin d) :
    partialPotential D B (j.val+1)=partialPotential D B j.val*prefixVolume D B (j.val+1) := by
  simp [partialPotential,range_succ,show j∉range d j.val from by simp [range],mul_comm]

def potentialStep : Text := .seq (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
  (.seq (scaleCell Gram.ratioCell Gram.ratioCell 32) (binary .mul Gram.productCell Gram.ratioCell Gram.productCell))
def potentialCore : Text := .seq (literal 1 Gram.ratioCell) (.seq (literal 1 Gram.productCell) (Gram.cols.code potentialStep))

def work {m d} (a : Gram.Data m d) (D k : ℕ) : Gram.Data m d :=
  {a with ratio := some (prefixVolume D a.basis k), product := some (partialPotential D a.basis k)}

theorem stepPath {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (D : ℕ) (sqD : h 32=some ((D : ℤ)*(D : ℤ))) (j : Fin d) (jv : h 16=some (j.val : ℤ))
    (sq : a.square j=some (gsSq a.basis j)) :
    Gram.DataRow (Gram.layout p m d hp bg) h potentialStep (work a D j.val) (work a D (j.val+1)) := by
  let l := Gram.layout p m d hp bg
  let x := prefixVolume D a.basis j.val
  let y := partialPotential D a.basis j.val
  let t := gsSq a.basis j
  let init := work a D j.val
  let b := {init with ratio := some (x*t)}
  let c := {init with ratio := some (prefixVolume D a.basis (j.val+1))}
  let first := binaryPath (l := l) (a := init.grid) .mul s.ratioAt (s.sqAt jv) s.ratioAt
    (show init.ratio=some x from rfl) sq
  have f : Row l h (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell) init.grid b.grid := by
    simpa only [Gram.updateRatio,Rational.Kind.value] using first
  obtain ⟨scaled⟩ := scalePath (l := l) (a := b.grid) s.ratioAt s.ratioAt 32 (x*t) ((D : ℤ)*D) rfl sqD
  have g : Row l h (scaleCell Gram.ratioCell Gram.ratioCell 32) b.grid c.grid := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,c,vol_step,b,x,t] using scaled
  let last := binaryPath (l := l) (a := c.grid) .mul s.productAt s.ratioAt s.productAt
    (show c.product=some y from rfl) (show c.ratio=some (prefixVolume D a.basis (j.val+1)) from rfl)
  exact ⟨f.seq (g.seq (by simpa only [Gram.updateProduct,Rational.Kind.value,pot_step,work,c,init,y] using last))⟩

theorem potentialPath {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (D : ℕ) (sqD : h 32=some ((D : ℤ)*(D : ℤ))) (free : Gram.Free Gram.cols h)
    (sq : ∀ j, a.square j=some (gsSq a.basis j)) :
    Gram.DataRow (Gram.layout p m d hp bg) h potentialCore a (work a D d) := by
  let l := Gram.layout p m d hp bg
  let b := {a with ratio := some 1}
  let one := literalPath (l := l) (a := a.grid) s.ratioAt 1
  let two := literalPath (l := l) (a := b.grid) s.productAt 1
  have f : Row l h (literal 1 Gram.ratioCell) a.grid b.grid := by simpa [Gram.updateRatio,b] using one
  have g : Row l h (literal 1 Gram.productCell) b.grid (work a D 0).grid := by
    simpa [Gram.updateProduct,b,work] using two
  obtain ⟨loop⟩ := Gram.cols.run l h (fun k => (work a D k).grid) d potentialStep s.rank free.1 free.2
    (fun j => stepPath hp bg (s.counter Gram.cols (by decide) (by decide) d j.val) a D
      (by simp [Gram.cols,Counter.env,sqD]) j (by simp [Gram.cols,Counter.env]) (sq j))
  exact ⟨f.seq (g.seq loop)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
