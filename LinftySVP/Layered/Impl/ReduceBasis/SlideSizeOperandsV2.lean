import LinftySVP.Layered.Impl.ReduceBasis.SlideDescentBoundsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSizeBounds
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

open private SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
open private SizePass.prefix_value SizePass.suffix_value from LinftySVP.Layered.Impl.ReduceBasis.SizeColumns

private theorem gram_mono {m d u w} {B : Mat m d} (G : Kern.GramWidth B u) (h : u ≤ w) : Kern.GramWidth B w :=
  ⟨fun r j => Kern.width_mono (G.basis r j) h,fun j r => Kern.width_mono (G.gs j r) h,
   fun j => Kern.width_mono (G.sq j) h,fun j k hk r => Kern.width_mono (G.resid j k hk r) h,
   fun j i lt => Kern.width_mono (G.dotv j i lt) h,fun j i lt => Kern.width_mono (G.ratio j i lt) h,
   fun j i lt r => Kern.width_mono (G.prod j i lt r) h⟩

private theorem descent {m d} (B : Mat m d) (full : FullColRank B) (D : ℕ) (pos : 0<D)
    (orig : ∀ r j, (B r j).den∣D) (n : ℕ) (hn : n ≤ d) (v : Point m) (b : ℕ)
    (sz : D.size ≤ b) (den : ∀ r, (v r).den∣D) (mag : ∀ r, |(v r:ℝ)| ≤ (2:ℝ)^b)
    (room : b+n*increase B ≤ limit B) :
    let W := dataWidth B
    Kern.DescentWidth B W n hn v ∧ (∀ i, bits (reductionCoefficients B n hn v i) ≤ W) ∧
      ∀ r, Rational.Width (SizePass.remainder B n hn v r) W := by
  intro W
  induction n generalizing v b with
  | zero =>
    have base : ∀ r, Rational.Width (v r) W := by
      intro r
      apply SlideGramSize.ofLength
      have h := encRat_length_le_of_abs_le_pow (v r) D b pos (den r) (mag r)
      dsimp only [W,dataWidth]; omega
    exact ⟨base,fun _ => Nat.zero_le _,by simpa only [SizePass.remainder_zero] using base⟩
  | succ k ih =>
    let i : Fin d := ⟨k,hn⟩
    let z := roundingCoefficient B v i
    let next := v-(z:ℚ) • col B i
    let inc := increase B
    have each := step B full D b v i pos sz orig den mag
    have more : (b+inc)+k*inc ≤ limit B := by rw [Nat.succ_mul] at room; dsimp only [inc]; omega
    obtain ⟨tail,coeffs,out⟩ := ih (Nat.le_of_succ_le hn) next (b+inc) (by omega) each.den each.mag more
    have bnd : b ≤ limit B := by dsimp only [inc] at more; omega
    have magBound : SlideGramSize.residualWidth B+m+(4*SlideVolume.volumeWidth B+3)+C5.width B+2=inc := rfl
    have pool : 6*(b+SlideGramSize.residualWidth B+m)+3+(4*SlideVolume.volumeWidth B+3) ≤ W ∧
        b+inc ≤ W ∧ 2*(b+inc)+5+(6*C5.width B+3) ≤ W ∧ 6*b+3 ≤ W := by
      dsimp only [W,dataWidth]; omega
    have vals (r : Fin m) : Rational.Width (v r) W := by
      apply SlideGramSize.ofLength
      exact (encRat_length_le_of_abs_le_pow _ D b pos (den r) (mag r)).trans (by omega)
    have cBound : bits z ≤ W := each.coeff.trans pool.2.1
    refine ⟨⟨vals,SlideGramSize.ofLength _ (each.dotLength.trans (by omega)),
      SlideGramSize.ofLength _ (each.ratioLength.trans pool.1),cBound,
      fun r => SlideGramSize.ofLength _ ((each.product r).trans pool.2.2.1),tail⟩,?_,?_⟩
    · intro j
      change bits ((reductionCoefficients B k _ next+Pi.single i z : Fin d → ℤ) j) ≤ W
      by_cases eq : j=i
      · subst j
        have empty := (reductionCoefficients_spec B k (Nat.le_of_succ_le hn) next).1 i le_rfl
        simpa only [Pi.add_apply,Pi.single_eq_same,empty,zero_add] using cBound
      · simpa only [Pi.add_apply,Pi.single_eq_of_ne eq,add_zero] using coeffs j
    · exact (SizePass.remainder_step B i v) ▸ out

/-- Operand bounds on every actual descending update, including the intermediate integer
correction and its product by an original column. This supplies the SizePass kernel for any cut. -/
theorem sizeOperands {m d} (B : Mat m d) (full : FullColRank B) (cut : ℕ) : Kern.SizeWidth B cut (dataWidth B) := by
  let s := C5.width B
  obtain ⟨D,pos,sz,den,mag⟩ := (SlideGramSize.Common.input B).bound
  have price (j : Fin d) := descent B full D pos den j.val j.isLt.le (col B j) s sz
    (fun r => den r j) (fun r => mag r j) (by
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_right _ (by omega : j.val ≤ d+1))
  have base := gram_mono (SlideGramSize.gramOperands B full) (Nat.le_add_right _ (16*(limit B+increase B+1)))
  refine ⟨base,fun j _ => (price j).1,?_,?_⟩
  · intro j i; unfold suffixCorrections
    split
    · exact Nat.zero_le _
    · exact (price j).2.1 i
  · intro r j
    by_cases small : j.val<cut
    · have h := congrFun (SizePass.prefix_value B cut j small) r
      change Rational.Width (col (reduceSuffix B cut) j r) _
      rw [h]; exact base.basis r j
    · have h := congrFun (SizePass.suffix_value B cut j small) r
      change Rational.Width (col (reduceSuffix B cut) j r) _
      rw [h]; exact (price j).2.2 r

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSizeBounds
