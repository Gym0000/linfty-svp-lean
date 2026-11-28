import LinftySVP.Layered.Impl.ReduceBasis.Kern4Widths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageGramWidths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Preprocessing FasterSVP.GDD26
open SlideGramSize (Common)
open private SlideGramSize.magnitude from LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2
open private SlideGramSize.lengthOfWidth SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
open private SlideSizeBounds.integer_size from LinftySVP.Layered.Impl.ReduceBasis.SlideDescentBoundsV2
open private SlideSizeBounds.gram_mono from LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2
open private SizePass.prefix_value SizePass.suffix_value from LinftySVP.Layered.Impl.ReduceBasis.SizeColumns

/-- Per-column increase in the bit bound for a descending size-reduction pass. -/
def sizeIncrease {m d} (B : Mat m d) :=
  ShortPage.gramResidual B+m+(4*SlideVolume.volumeWidth B+3)+C5.width B+2

private def sizeLimit {m d} (B : Mat m d) := C5.width B+(d+1)*sizeIncrease B

/-- Covers the Gram table and every intermediate of the descending pass. -/
def sizeData {m d} (B : Mat m d) := ShortPage.gramData B+16*(sizeLimit B+sizeIncrease B+1)

/-- Recursing on the number of unprocessed columns increases the magnitude
exponent by a fixed amount. All residual denominators continue to divide D. -/
private structure Step {m d} (B : Mat m d) (D b : ℕ) (v : Point m) (i : Fin d) : Prop where
  dotLength : (encRat (v ⬝ᵥ rationalGS B i)).length ≤ 6*(b+ShortPage.gramResidual B+m)+3
  ratioLength : (encRat ((v ⬝ᵥ rationalGS B i)/gsSq B i)).length ≤ 
    6*(b+ShortPage.gramResidual B+m)+3+(4*SlideVolume.volumeWidth B+3)
  coeff : bits (roundingCoefficient B v i) ≤ b+sizeIncrease B
  product : ∀ r, (encRat ((roundingCoefficient B v i : ℚ)*B r i)).length ≤ 
    2*(b+sizeIncrease B)+5+(6*C5.width B+3)
  den : ∀ r, ((v-(roundingCoefficient B v i:ℚ) • col B i) r).den ∣ D
  mag : ∀ r, |(((v-(roundingCoefficient B v i:ℚ) • col B i) r:ℚ):ℝ)| ≤ (2:ℝ)^(b+sizeIncrease B)

private theorem step {m d} (B : Mat m d) (rank : FullColRank B) (D b : ℕ) (v : Point m) (i : Fin d)
    (pos : 0<D) (sz : D.size ≤ b) (basisDen : ∀ r j, (B r j).den∣D)
    (vD : ∀ r, (v r).den∣D) (vM : ∀ r, |(v r:ℝ)| ≤ (2:ℝ)^b) : Step B D b v i := by
  let t := ShortPage.gramResidual B
  let y := gsSq B i
  let x := v ⬝ᵥ rationalGS B i
  let c := x/y
  let invBound := 4*SlideVolume.volumeWidth B+3
  let e := b+t+m+invBound
  let z := roundingCoefficient B v i
  have g : Common (fun r (_ : Fin 1) => rationalGS B i r) t := by
    have h := ShortPage.residual_common B rank i i.val le_rfl
    rw [Gram.projected_column] at h; exact h
  have vBounds : Common (fun r (_ : Fin 1) => v r) b := ⟨D,pos,sz,fun r _ => vD r,fun r _ => vM r⟩
  let dots := vBounds.transpose.mul g
  have dx : (encRat x).length ≤ 6*(b+t+m)+3 := dots.entry 0 0
  have mx : |(x:ℝ)| ≤ (2:ℝ)^(b+t+m) := by obtain ⟨_,_,_,_,p⟩ := dots.bound; exact p 0 0
  have invLen : (encRat y⁻¹).length ≤ invBound := by
    rw [encRat_inv_length]; exact SlideGramSize.lengthOfWidth _ (SlideVolume.operands B rank i).2.1
  have mc : |(c:ℝ)| ≤ (2:ℝ)^e := by
    dsimp only [c,e]; rw [div_eq_mul_inv,Rat.cast_mul,abs_mul,pow_add]
    exact mul_le_mul mx (SlideGramSize.magnitude _ invLen) (abs_nonneg _) (by positivity)
  have rr : z=round c := by dsimp only [z,c,x,y,roundingCoefficient]; rw [Gram.norm_dot]
  have mz : |(z:ℝ)| ≤ (2:ℝ)^(e+1) := by
    have near : |(c:ℝ)-(z:ℝ)| ≤ 1/2 := by simpa only [rr,Rat.round_cast] using abs_sub_round (c:ℝ)
    have triangle : |(z:ℝ)| ≤ |(c:ℝ)|+|(c:ℝ)-(z:ℝ)| := by
      simpa only [sub_sub_cancel] using abs_sub (c:ℝ) ((c:ℝ)-(z:ℝ))
    rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := e)]
  have zBits : bits z ≤ b+sizeIncrease B := by
    have h := SlideSizeBounds.integer_size mz
    dsimp only [sizeIncrease,t,invBound,e] at *; omega
  refine ⟨dx,?_,zBits,?_,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact (Encoding.encRat_mul_length_le _ _).trans (Nat.add_le_add dx invLen)
  · intro r
    have zLen : (encRat (z:ℚ)).length ≤ 2*(b+sizeIncrease B)+5 := by
      rw [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
      change z.natAbs.size ≤ b+sizeIncrease B at zBits; omega
    exact (Encoding.encRat_mul_length_le _ _).trans (Nat.add_le_add zLen ((Common.input B).entry r i))
  · intro r
    change (v r - (z:ℚ)*B r i).den ∣ D
    apply (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd (vD r) ?_)
    exact (Rat.mul_den_dvd ..).trans (by simpa only [Rat.den_intCast,one_mul] using basisDen r i)
  · intro r
    change |((v r-(z:ℚ)*B r i:ℚ):ℝ)| ≤ _
    rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_intCast]
    have bm : |(B r i:ℝ)| ≤ (2:ℝ)^(C5.width B) := by
      obtain ⟨_,_,_,_,h⟩ := (Common.input B).bound; exact h r i
    have zm := mul_le_mul mz bm (abs_nonneg _) (by positivity)
    have vm : |(v r:ℝ)| ≤ (2:ℝ)^(e+1+C5.width B) := (vM r).trans (pow_le_pow_right₀ (by norm_num) (by dsimp [e]; omega))
    rw [←pow_add] at zm
    have total : b+sizeIncrease B=e+1+C5.width B+1 := by dsimp [e,invBound,t,sizeIncrease]; omega
    rw [total,pow_succ]
    exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)

private theorem descent {m d} (B : Mat m d) (full : FullColRank B) (D : ℕ) (pos : 0<D)
    (orig : ∀ r j, (B r j).den∣D) (n : ℕ) (hn : n ≤ d) (v : Point m) (b : ℕ)
    (sz : D.size ≤ b) (den : ∀ r, (v r).den∣D) (mag : ∀ r, |(v r:ℝ)| ≤ (2:ℝ)^b)
    (room : b+n*sizeIncrease B ≤ sizeLimit B) :
    let W := sizeData B
    Kern.DescentWidth B W n hn v ∧ (∀ i, bits (reductionCoefficients B n hn v i) ≤ W) ∧
      ∀ r, Rational.Width (SizePass.remainder B n hn v r) W := by
  intro W
  induction n generalizing v b with
  | zero =>
    have base : ∀ r, Rational.Width (v r) W := by
      intro r
      apply SlideGramSize.ofLength
      have h := encRat_length_le_of_abs_le_pow (v r) D b pos (den r) (mag r)
      dsimp only [W,sizeData]; omega
    exact ⟨base,fun _ => Nat.zero_le _,by simpa only [SizePass.remainder_zero] using base⟩
  | succ k ih =>
    let i : Fin d := ⟨k,hn⟩
    let z := roundingCoefficient B v i
    let next := v-(z:ℚ) • col B i
    let inc := sizeIncrease B
    have each := step B full D b v i pos sz orig den mag
    have more : (b+inc)+k*inc ≤ sizeLimit B := by rw [Nat.succ_mul] at room; dsimp only [inc]; omega
    obtain ⟨tail,coeffs,out⟩ := ih (Nat.le_of_succ_le hn) next (b+inc) (by omega) each.den each.mag more
    have bnd : b ≤ sizeLimit B := by dsimp only [inc] at more; omega
    have magBound : ShortPage.gramResidual B+m+(4*SlideVolume.volumeWidth B+3)+C5.width B+2=inc := rfl
    have pool : 6*(b+ShortPage.gramResidual B+m)+3+(4*SlideVolume.volumeWidth B+3) ≤ W ∧
        b+inc ≤ W ∧ 2*(b+inc)+5+(6*C5.width B+3) ≤ W ∧ 6*b+3 ≤ W := by
      dsimp only [W,sizeData]; omega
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
theorem sizeOperands_linearData {m d} (B : Mat m d) (full : FullColRank B) (cut : ℕ) : Kern.SizeWidth B cut (sizeData B) := by
  let s := C5.width B
  obtain ⟨D,pos,sz,den,mag⟩ := (SlideGramSize.Common.input B).bound
  have price (j : Fin d) := descent B full D pos den j.val j.isLt.le (col B j) s sz
    (fun r => den r j) (fun r => mag r j) (by
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_right _ (by omega : j.val ≤ d+1))
  have base := SlideSizeBounds.gram_mono (ShortPage.gram_operands B full) (Nat.le_add_right _ (16*(sizeLimit B+sizeIncrease B+1)))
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

/-- The descending pass has dimension degree two and input-width degree one. -/
theorem sizeData_linear {m d} (B : Mat m d) : sizeData B ≤ 4096*(m+d+2)^2*(width B+2) := by
  obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (show m+d ≤ width B by unfold C5.width; omega)
  unfold sizeData sizeLimit sizeIncrease ShortPage.gramData ShortPage.gramResidual
    SlideGramSize.inverseWidth SlideVolume.volumeWidth
  rw [eq]
  ring_nf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
