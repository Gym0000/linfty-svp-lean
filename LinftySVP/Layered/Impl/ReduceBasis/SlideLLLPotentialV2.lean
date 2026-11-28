import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeCoreV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeArrayV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern LLL Preprocessing FasterSVP.GDD26

open private SlideVolume.scaleB from LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeCoreV2

def potentialWidth {m d} (B : Mat m d) := 6*C5.width B*d*d+SlideVolume.volumeWidth B+2

theorem partialWidth {m d} (B : Mat m d) (full : FullColRank B) (k : ℕ) :
    Rational.Width (partialPotential (denominator B) B k) (potentialWidth B) := by
  choose v pos value bound using (fun i : Fin d => SlideVolume.prefixInteger B full (Nat.succ_le_of_lt i.isLt))
  let T := 2^(6*C5.width B*d)
  let P := ∏ j ∈ LLL.range d k, v j
  have eq : partialPotential (denominator B) B k=(P:ℚ) := by simp only [partialPotential,value,P,Nat.cast_prod]
  have cmp : P ≤ T^d := by
    calc
      P ≤ ∏ j : Fin d, v j := Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun i _ _ => pos i)
      _ ≤ ∏ _ : Fin d, T := Finset.prod_le_prod' fun j _ => bound j
      _ = _ := by simp
  have pw : P.size ≤ 6*C5.width B*d*d+1 := by
    dsimp only [T] at cmp
    rw [←pow_mul] at cmp
    exact Nat.size_le.mpr (cmp.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  rw [eq]
  exact ⟨by rw [Rat.num_natCast]; change P.size ≤ _; unfold potentialWidth; omega,
    by rw [Rat.den_natCast]; change 1 ≤ _; unfold potentialWidth; omega⟩

def potentialStepFee (W : ℕ) := (92+60*W)+((87+60*W)+(92+60*W))
def potentialFee (d W : ℕ) := 10+(10+Kern.loopSteps d (potentialStepFee W))

private theorem stepB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (full : FullColRank a.basis) (j : Fin d) (jv : h 16=some (j.val:ℤ)) (sq : a.square j=some (gsSq a.basis j))
    (ds : h 32=some ((denominator a.basis:ℤ)*denominator a.basis)) (E : Env T X (Gram.layout p m d hp bg) h)
    (wide : 2*potentialWidth a.basis+1 ≤ X) :
    let l := Gram.layout p m d hp bg
    let D := denominator a.basis
    BRow T X l h potentialStep (work a D j.val).grid (work a D (j.val+1)).grid (potentialStepFee (potentialWidth a.basis)) := by
  intro l D
  let B := a.basis
  let W := potentialWidth B
  have wx : W ≤ X := by change 2*W+1 ≤ X at wide; omega
  have vw : SlideVolume.volumeWidth B ≤ W := by dsimp only [W,potentialWidth]; omega
  let x := prefixVolume D B j.val
  let y := partialPotential D B j.val
  let z := gsSq B j
  let init := work a D j.val
  let b := {init with ratio := some (x*z)}
  let c := {init with ratio := some (prefixVolume D B (j.val+1))}
  obtain ⟨xw,zw,prod,dw⟩ := SlideVolume.operands B full j
  have prefWidth := Kern.width_mono (SlideVolume.prefixWidth B full (Nat.succ_le_of_lt j.isLt)) vw
  have pw : Rational.Width (x*z*(((D:ℤ)*D:ℤ):ℚ)) X := by
    simpa only [LLL.vol_step,Int.cast_mul,Int.cast_natCast,x,z,D] using (width_mono prefWidth wx)
  have first : BRow T X l h (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
      init.grid b.grid (92+60*W) := by
    simpa only [Gram.updateRatio,Rational.Kind.value,b,init,work,x,z,B] using
      (Kern.binaryB (a := init.grid) E .mul s.ratioAt (s.sqAt jv) s.ratioAt
        (show init.ratio=some x from rfl) sq (width_mono xw vw) (width_mono zw vw) (width_mono prod (vw.trans wx)) wide)
  have factor : Rational.Width (((D:ℤ)*D:ℤ):ℚ) W := by
    simpa only [Int.cast_mul,Int.cast_natCast] using (width_mono dw vw)
  have middle : BRow T X l h (scaleCell Gram.ratioCell Gram.ratioCell 32) b.grid c.grid (87+60*W) := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,b,c,LLL.vol_step,x,z,B] using
      (SlideVolume.scaleB (a := b.grid) E s.ratioAt s.ratioAt 32 (x*z) _ rfl ds (width_mono prod vw) factor pw wide)
  have price : Rational.Width (y*prefixVolume D B (j.val+1)) X := by
    simpa only [LLL.pot_step,y,D] using (width_mono (partialWidth B full (j.val+1)) wx)
  have last := Kern.binaryB (a := c.grid) E .mul s.productAt s.ratioAt s.productAt
    (show c.product=some y from rfl) (show c.ratio=some (prefixVolume D B (j.val+1)) from rfl)
    (partialWidth B full j.val) prefWidth price wide
  apply first.seq; apply middle.seq
  simpa only [Rational.Kind.value,Gram.updateProduct,c,init,work,LLL.pot_step,y,B] using last

theorem potentialB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (full : FullColRank a.basis) (ds : h 32=some ((denominator a.basis:ℤ)*denominator a.basis))
    (fc : Gram.Free Gram.cols h) (sq : ∀ j, a.square j=some (gsSq a.basis j))
    (E : Env T X (Gram.layout p m d hp bg) h) (dT : d ≤ T) (wide : 2*potentialWidth a.basis+1 ≤ X) :
    let D := denominator a.basis
    let l := Gram.layout p m d hp bg
    BRow T X l h potentialCore a.grid (work a D d).grid (potentialFee d (potentialWidth a.basis)) := by
  intro D l
  let b := {a with ratio := some 1}
  have one : bits (1:ℤ) ≤ X := by rw [bits_one]; omega
  have first : BRow T X l h (literal 1 Gram.ratioCell) a.grid b.grid 10 := by
    simpa only [b,Gram.updateRatio,Int.cast_one] using (literalB (a := a.grid) E s.ratioAt 1 one)
  have second : BRow T X l h (literal 1 Gram.productCell) b.grid (work a D 0).grid 10 := by
    simpa only [b,work,Gram.updateProduct,LLL.vol_zero,LLL.pot_zero,Int.cast_one] using (literalB (a := b.grid) E s.productAt 1 one)
  apply first.seq; apply second.seq
  apply counterB Gram.cols l h (fun k => (work a D k).grid) d potentialStep _ s.rank fc.1 fc.2 E.hT dT E.hX
  intro j
  let st := s.counter Gram.cols (by decide) (by decide) d j.val
  exact stepB hp bg st a full j (by simp [Gram.cols,Counter.env]) (sq j)
    (by simpa [Gram.cols,Counter.env] using ds) (E.counter Gram.cols dT j.isLt.le) wide

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
