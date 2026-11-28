import LinftySVP.Layered.Impl.ReduceBasis.SlideDualPrefixBoundsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

open SlideGramSize (Common)
open private SlideGramSize.ofLength SlideGramSize.lengthOfWidth from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

structure Operands {m d} (B : Mat m d) (i j : Fin d) (W : ℕ) : Prop where
  current : ∀ r, Rational.Width (dualPrefix B i j.val r) W
  dot : Rational.Width (dualPrefix B i j.val ⬝ᵥ col B j) W
  difference : Rational.Width (dualPrefix B i j.val ⬝ᵥ col B j - if i=j then 1 else 0) W
  quotient : Rational.Width ((dualPrefix B i j.val ⬝ᵥ col B j - if i=j then 1 else 0)/gsSq B j) W
  correction : ∀ r, Rational.Width (((dualPrefix B i j.val ⬝ᵥ col B j - if i=j then 1 else 0)/gsSq B j)*rationalGS B j r) W
  next : ∀ r, Rational.Width (dualPrefix B i (j.val+1) r) W

theorem operands {m d} (B : Mat m d) (full : FullColRank B) (i j : Fin d) :
    Operands B i j (SlideSizeBounds.dataWidth B) := by
  let s := C5.width B
  let t := SlideGramSize.residualWidth B
  let W := SlideSizeBounds.dataWidth B
  let f := factorWidth B
  let inc := increase B
  let b := 1+j.val*inc
  let v := dualPrefix B i j.val
  let x := v ⬝ᵥ col B j
  let delta : ℚ := if i=j then 1 else 0
  have incEq : inc=SlideSizeBounds.increase B := by dsimp only [inc,increase,SlideSizeBounds.increase,factorWidth]; omega
  have row := prefixCommon B full i j.val j.isLt.le
  have dots := row.transpose.mul ((Common.input B).select id (fun _:Fin 1 => j))
  have dlen : (encRat x).length ≤ 6*(b+s+m)+3 := dots.entry 0 0
  have z : Common (fun (_ _ : Fin 1) => delta) 1 := by
    refine ⟨1,by decide,by decide,?_,?_⟩
    all_goals intro _ _; dsimp [delta]; split <;> norm_num
  have diff : (encRat (x-delta)).length ≤ 6*((b+s+m)+1+1)+3 := (dots.sub z).entry 0 0
  have yLen : (encRat (gsSq B j)⁻¹).length ≤ f := by rw [encRat_inv_length]; exact SlideGramSize.lengthOfWidth _ (SlideVolume.operands B full j).2.1
  have qlen : (encRat ((x-delta)/gsSq B j)).length ≤ (6*((b+s+m)+1+1)+3)+f := by
    rw [div_eq_mul_inv]; exact (Encoding.encRat_mul_length_le ..).trans (Nat.add_le_add diff yLen)
  have gs : Common (columnMatrix (rationalGS B j)) t := by
    have h := SlideGramSize.residualCommon B full j j.val le_rfl; rw [Gram.projected_column] at h; exact h
  have large : b+inc ≤ SlideSizeBounds.limit B+inc := by
    have mul := Nat.mul_le_mul_right inc (show j.val ≤ d+1 by omega)
    have sp : 1 ≤ s := by dsimp [s,C5.width]; omega
    dsimp only [b,SlideSizeBounds.limit]; rw [←incEq]; omega
  have incVal : s+m+f+t+2=inc := rfl
  have money : (6*((b+s+m)+1+1)+3)+f+(6*t+3) ≤ W ∧ 6*(b+inc)+3 ≤ W := by
    dsimp only [W,SlideSizeBounds.dataWidth]; rw [←incEq]; omega
  refine ⟨fun r => SlideGramSize.ofLength _ ((row.entry r 0).trans (by change 6*b+3 ≤ W; omega)),
    SlideGramSize.ofLength _ (dlen.trans (by omega)),SlideGramSize.ofLength _ (diff.trans (by omega)),
    SlideGramSize.ofLength _ (qlen.trans (by omega)),?_,?_⟩
  · intro r; apply SlideGramSize.ofLength
    exact (Encoding.encRat_mul_length_le _ _).trans ((Nat.add_le_add qlen (gs.entry r 0)).trans money.1)
  · intro r
    have h := (prefixCommon B full i (j.val+1) j.isLt).entry r 0
    rw [show 1+(j.val+1)*increase B=b+inc by dsimp only [b,inc]; ring] at h
    exact SlideGramSize.ofLength _ (h.trans money.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
