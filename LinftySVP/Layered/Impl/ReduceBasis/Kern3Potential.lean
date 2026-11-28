import LinftySVP.Layered.Impl.ReduceBasis.Kern3Widths
import LinftySVP.Layered.Impl.ReduceBasis.TopFillVolumeArray

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open LLL
open SlideLLL (potentialWidth potentialStepFee potentialFee)

private theorem potentialStepB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (words : PotentialWidths a.basis (potentialWidth a.basis)) (j : Fin d) (jv : h 16=some (j.val:ℤ)) (sq : a.square j=some (gsSq a.basis j))
    (ds : h 32=some ((denominator a.basis:ℤ)*denominator a.basis)) (E : Top.FillArray.Env T X (Gram.layout p m d hp bg) h)
    (wide : 2*potentialWidth a.basis+1 ≤ X) :
    let l := Gram.layout p m d hp bg
    let D := denominator a.basis
    BRow T X l h potentialStep (work a D j.val).grid (work a D (j.val+1)).grid (potentialStepFee (potentialWidth a.basis)) := by
  intro l D
  let B := a.basis
  let W := potentialWidth B
  have wx : W ≤ X := by change 2*W+1 ≤ X at wide; omega
  let x := prefixVolume D B j.val
  let y := partialPotential D B j.val
  let z := gsSq B j
  let init := work a D j.val
  let b := {init with ratio := some (x*z)}
  let c := {init with ratio := some (prefixVolume D B (j.val+1))}
  obtain ⟨zw,prod,dw⟩ := words.step j
  have xw := words.prefixWidth j.val j.isLt.le
  have prefWidth := words.prefixWidth (j.val+1) j.isLt
  have pw : Rational.Width (x*z*(((D:ℤ)*D:ℤ):ℚ)) X := by
    simpa only [LLL.vol_step,Int.cast_mul,Int.cast_natCast,x,z,D] using (width_mono prefWidth wx)
  have first : BRow T X l h (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
      init.grid b.grid (92+60*W) := by
    simpa only [Gram.updateRatio,Rational.Kind.value,b,init,work,x,z,B] using
      (Top.FillArray.binaryB (a := init.grid) E .mul s.ratioAt (s.sqAt jv) s.ratioAt
        (show init.ratio=some x from rfl) sq xw zw (width_mono prod wx) wide (by decide) (by decide) (by decide))
  have factor : Rational.Width (((D:ℤ)*D:ℤ):ℚ) W := by
    simpa only [Int.cast_mul,Int.cast_natCast] using dw
  have middle : BRow T X l h (scaleCell Gram.ratioCell Gram.ratioCell 32) b.grid c.grid (87+60*W) := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,b,c,LLL.vol_step,x,z,B] using
      (Top.FillArray.scaleB (a := b.grid) E s.ratioAt s.ratioAt 32 (x*z) _ rfl ds prod factor pw wide (by decide) (by decide))
  have price : Rational.Width (y*prefixVolume D B (j.val+1)) X := by
    simpa only [LLL.pot_step,y,D] using (width_mono (words.partialWidth (j.val+1)) wx)
  have last := Top.FillArray.binaryB (a := c.grid) E .mul s.productAt s.ratioAt s.productAt
    (show c.product=some y from rfl) (show c.ratio=some (prefixVolume D B (j.val+1)) from rfl)
    (words.partialWidth j.val) prefWidth price wide (by decide) (by decide) (by decide)
  apply first.seq; apply middle.seq
  simpa only [Rational.Kind.value,Gram.updateProduct,c,init,work,LLL.pot_step,y,B] using last

theorem potentialB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (words : PotentialWidths a.basis (potentialWidth a.basis)) (ds : h 32=some ((denominator a.basis:ℤ)*denominator a.basis))
    (fc : Gram.Free Gram.cols h) (sq : ∀ j, a.square j=some (gsSq a.basis j))
    (E : Top.FillArray.Env T X (Gram.layout p m d hp bg) h) (dT : d ≤ T) (wide : 2*potentialWidth a.basis+1 ≤ X) :
    let D := denominator a.basis
    let l := Gram.layout p m d hp bg
    BRow T X l h potentialCore a.grid (work a D d).grid (potentialFee d (potentialWidth a.basis)) := by
  intro D l
  let b := {a with ratio := some 1}
  have one : bits (1:ℤ) ≤ X := by rw [bits_one]; omega
  have first : BRow T X l h (literal 1 Gram.ratioCell) a.grid b.grid 10 := by
    simpa only [b,Gram.updateRatio,Int.cast_one] using (Top.FillArray.literalB (a := a.grid) E s.ratioAt 1 one (by decide))
  have second : BRow T X l h (literal 1 Gram.productCell) b.grid (work a D 0).grid 10 := by
    simpa only [b,work,Gram.updateProduct,LLL.vol_zero,LLL.pot_zero,Int.cast_one] using (Top.FillArray.literalB (a := b.grid) E s.productAt 1 one (by decide))
  apply first.seq; apply second.seq
  apply counterB Gram.cols l h (fun k => (work a D k).grid) d potentialStep _ s.rank fc.1 fc.2 E.hT dT E.hX
  intro j
  let st := s.counter Gram.cols (by decide) (by decide) d j.val
  exact potentialStepB hp bg st a words j (by simp [Gram.cols,Counter.env]) (sq j)
    (by simpa [Gram.cols,Counter.env] using ds) (E.counter Gram.cols dT j.isLt.le) wide

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
