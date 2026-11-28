import LinftySVP.Layered.Impl.ReduceBasis.TopFillCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern SlideVolume FasterSVP.GDD26

/-! Each normalized multiplication has its own bounded execution; neither
the denominator nor its square is treated as an address. -/
theorem productB {p m d h T X} (hp : 257<p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (q : ℕ) (bound : q≤d) (ix : h 22=some (q:ℤ)) (scale : h 32=some ((denominator a.basis:ℤ)*denominator a.basis))
    (free : Gram.Free count h) (sq : ∀ j, a.square j=some (gsSq a.basis j))
    (rank : FullColRank a.basis) (E : Env T X (Gram.layout p m d hp bg) h) (qT : q≤T)
    (wide : 2*volumeWidth a.basis+1≤X) :
    let l := Gram.layout p m d hp bg
    BRow T X l h core a.grid (powered a (denominator a.basis) q).grid (productSteps q (volumeWidth a.basis)) := by
  intro l
  let B := a.basis
  let D := denominator B
  let W := volumeWidth B
  let state := powered a D
  have wx : W≤X := by change 2*W+1≤X at wide; omega
  have init : BRow T X l h (literal 1 Gram.ratioCell) a.grid (state 0).grid 10 := by
    simpa only [state,powered,LLL.vol_zero,Int.cast_one,Gram.updateRatio] using
      (literalB (a := a.grid) E s.ratioAt 1 (by rw [bits_one]; omega) (by decide))
  apply init.seq
  apply counterB count l h (fun k => (state k).grid) q stepCode _ ix free.1 free.2 E.hT qT E.hX
  intro i
  let j : Fin d := i.castLE bound
  let hh := count.env h q i.val
  let st := s.counter count (by decide) (by decide) q i.val
  have E' := E.counter count qT i.isLt.le
  have col : hh 16=some (j.val:ℤ) := by simp [hh,j,count,Counter.env]
  have ds : hh 32=some ((D:ℤ)*D) := by simp [hh,D,B,count,Counter.env,scale]
  let x := prefixVolume D B j.val
  let y := gsSq B j
  let t := {a with ratio := some (x*y)}
  obtain ⟨xw,yw,pw,dw⟩ := SlideVolume.operands B rank j
  have first : BRow T X l hh (binary .mul Gram.ratioCell (Gram.sqCell 16) Gram.ratioCell)
      (state j.val).grid t.grid (92+60*W) := by
    simpa only [Gram.updateRatio,Rational.Kind.value,hh,t,y,state,powered] using
      (binaryB (a := (state j.val).grid) E' .mul st.ratioAt (st.sqAt col) st.ratioAt
        (show (state j.val).ratio=some x from rfl) (sq j) xw yw (width_mono pw wx) wide (by decide) (by decide) (by decide))
  have dw' : Rational.Width (((D:ℤ)*D:ℤ):ℚ) W := by simpa only [Int.cast_mul,Int.cast_natCast] using dw
  have wr : Rational.Width ((x*y)*(((D:ℤ)*D:ℤ):ℚ)) X := by
    simpa only [Int.cast_mul,Int.cast_natCast,LLL.vol_step,x,y] using
      (width_mono (prefixWidth B rank (Nat.succ_le_of_lt j.isLt)) wx)
  have last := scaleB (a := t.grid) E' st.ratioAt st.ratioAt 32 (x*y) _ rfl ds pw dw' wr wide (by decide) (by decide)
  have next : BRow T X l hh (LLL.scaleCell Gram.ratioCell Gram.ratioCell 32) t.grid (state (j.val+1)).grid (87+60*W) := by
    simpa only [Gram.updateRatio,Int.cast_mul,Int.cast_natCast,state,powered,LLL.vol_step,t,x,y,B] using last
  exact first.seq next

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
