import LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
import LinftySVP.Layered.Impl.ReduceBasis.KernSize

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSizeBounds
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

open SlideGramSize (Common residualWidth gramWidth residualCommon)
open private SlideGramSize.magnitude from LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2
open private SlideGramSize.lengthOfWidth SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

def increase {m d} (B : Mat m d) := residualWidth B+m+(4*SlideVolume.volumeWidth B+3)+C5.width B+2
def limit {m d} (B : Mat m d) := C5.width B+(d+1)*increase B
def dataWidth {m d} (B : Mat m d) := gramWidth B+16*(limit B+increase B+1)

private theorem integer_size {z : ℤ} {t : ℕ} (h : |(z:ℝ)| ≤ (2:ℝ)^t) : bits z ≤ t+1 := by
  have mag : (z.natAbs:ℝ) ≤ (2:ℝ)^t := by simpa only [Nat.cast_natAbs,Int.cast_abs] using h
  have le : z.natAbs ≤ 2^t := by exact_mod_cast mag
  exact Nat.size_le.mpr (le.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

/-- Recursing on the number of unprocessed columns increases the magnitude
exponent by a fixed amount. All residual denominators continue to divide D. -/
structure Step {m d} (B : Mat m d) (D b : ℕ) (v : Point m) (i : Fin d) : Prop where
  dotLength : (encRat (v ⬝ᵥ rationalGS B i)).length ≤ 6*(b+residualWidth B+m)+3
  ratioLength : (encRat ((v ⬝ᵥ rationalGS B i)/gsSq B i)).length ≤ 
    6*(b+residualWidth B+m)+3+(4*SlideVolume.volumeWidth B+3)
  coeff : bits (roundingCoefficient B v i) ≤ b+increase B
  product : ∀ r, (encRat ((roundingCoefficient B v i : ℚ)*B r i)).length ≤ 
    2*(b+increase B)+5+(6*C5.width B+3)
  den : ∀ r, ((v-(roundingCoefficient B v i:ℚ) • col B i) r).den ∣ D
  mag : ∀ r, |(((v-(roundingCoefficient B v i:ℚ) • col B i) r:ℚ):ℝ)| ≤ (2:ℝ)^(b+increase B)

theorem step {m d} (B : Mat m d) (rank : FullColRank B) (D b : ℕ) (v : Point m) (i : Fin d)
    (pos : 0<D) (sz : D.size ≤ b) (basisDen : ∀ r j, (B r j).den∣D)
    (vD : ∀ r, (v r).den∣D) (vM : ∀ r, |(v r:ℝ)| ≤ (2:ℝ)^b) : Step B D b v i := by
  let t := residualWidth B
  let y := gsSq B i
  let x := v ⬝ᵥ rationalGS B i
  let c := x/y
  let invBound := 4*SlideVolume.volumeWidth B+3
  let e := b+t+m+invBound
  let z := roundingCoefficient B v i
  have g : Common (fun r (_ : Fin 1) => rationalGS B i r) t := by
    have h := residualCommon B rank i i.val le_rfl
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
  have zBits : bits z ≤ b+increase B := by
    have h := integer_size mz
    dsimp only [increase,t,invBound,e] at *; omega
  refine ⟨dx,?_,zBits,?_,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact (Encoding.encRat_mul_length_le _ _).trans (Nat.add_le_add dx invLen)
  · intro r
    have zLen : (encRat (z:ℚ)).length ≤ 2*(b+increase B)+5 := by
      rw [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast,Nat.size_one]
      change z.natAbs.size ≤ b+increase B at zBits; omega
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
    have total : b+increase B=e+1+C5.width B+1 := by dsimp [e,invBound,t,increase]; omega
    rw [total,pow_succ]
    exact (abs_sub _ _).trans (by rw [abs_mul]; linarith)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSizeBounds
