import LinftySVP.Layered.Impl.ReduceBasis.SlideVolume
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleDomainV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.initial_volume_bounds C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.prefix_cleared_integer C5.ArithmeticProof.clear_integral
  C5.ArithmeticProof.denominator_positive from LinftySVP.Layered.Proofs.C5.Arithmetic

def volumeWidth {m d} (B : Mat m d) := 6*width B*d+2*width B+2

private theorem size_pow {x w : ℕ} (h : x≤2^w) : x.size≤w+1 :=
  Nat.size_le.mpr (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))

private theorem fractionWidth {a b w : ℕ} (hb : 0<b) (x : a.size≤w) (y : b.size≤w) :
    Rational.Width ((a:ℚ)/b) w := by
  let z := (a:ℚ)/b
  obtain ⟨c,hn,hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (a:ℤ) (d := (b:ℤ)) (by exact_mod_cast hb.ne')
  change (a:ℤ)=c*z.num at hn
  change (b:ℤ)=c*(z.den:ℤ) at hd
  have nz : c≠0 := by rintro rfl; simp at hd; omega
  have hc := Int.natAbs_pos.mpr nz
  have left : a=c.natAbs*z.num.natAbs := by simpa only [Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs hn
  have right : b=c.natAbs*z.den := by simpa only [Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs hd
  refine ⟨(Nat.size_le_size (show z.num.natAbs≤a from left ▸ Nat.le_mul_of_pos_left _ hc)).trans x,?_⟩
  exact (Nat.size_le_size (show z.den≤b from right ▸ Nat.le_mul_of_pos_left _ hc)).trans y

theorem prefixInteger {m d} (B : Mat m d) (rank : FullColRank B) {k : ℕ} (hk : k≤d) :
    ∃ a : ℕ, 0<a ∧ prefixVolume (denominator B) B k=a ∧ a≤2^(6*width B*d) := by
  obtain ⟨a,pos,eq⟩ := C5.ArithmeticProof.prefix_cleared_integer B rank _ k hk
    (C5.ArithmeticProof.denominator_positive B) (C5.ArithmeticProof.clear_integral B)
  have bound := (C5.initial_volume_bounds B rank).1 k
  rw [eq] at bound
  exact ⟨a,pos,eq,by exact_mod_cast bound⟩

/-- Both multiplications performed by stepCode, including the intermediate
unscaled product. The same estimate is independent of the position and of any RAM address. -/
theorem operands {m d} (B : Mat m d) (rank : FullColRank B) (j : Fin d) :
    let D := denominator B
    let P := prefixVolume D B j.val
    let G := gsSq B j
    let w := volumeWidth B
    Rational.Width P w ∧ Rational.Width G w ∧ Rational.Width (P*G) w ∧ Rational.Width ((D:ℚ)*D) w := by
  intro D P G w
  let e := 6*width B*d
  obtain ⟨a,posA,eqA,leA⟩ := prefixInteger B rank j.isLt.le
  obtain ⟨b,_,eqB,leB⟩ := prefixInteger B rank (Nat.succ_le_of_lt j.isLt)
  have posD : 0<D := C5.ArithmeticProof.denominator_positive B
  have leD : D≤2^(width B) := (C5.denominator_le_bits B).trans (Nat.pow_le_pow_right (by decide) (by unfold C5.width; omega))
  have square : D*D≤2^(width B+width B) := by rw [pow_add]; exact Nat.mul_le_mul leD leD
  have den : a*(D*D)≤2^(e+(width B+width B)) := by rw [pow_add]; exact Nat.mul_le_mul leA square
  have sizeA := size_pow leA
  have sizeB := size_pow leB
  have sizeD := size_pow square
  have sizeDen := size_pow den
  have step := LLL.vol_step D B j
  change prefixVolume D B (j.val+1)=P*G*((D:ℚ)*D) at step
  rw [eqB] at step
  have first : P=(a:ℚ) := eqA
  have factors : G=(b:ℚ)/(a*(D*D):ℕ) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.mul_pos posA (Nat.mul_pos posD posD)).ne')).mpr
    rw [first] at step
    push_cast
    linear_combination -step
  have unscaled : P*G=(b:ℚ)/(D*D:ℕ) := by
    apply (eq_div_iff (by exact_mod_cast (Nat.mul_pos posD posD).ne')).mpr
    push_cast; exact step.symm
  have bounds : a.size≤w ∧ b.size≤w ∧ (D*D).size≤w ∧ (a*(D*D)).size≤w ∧ 1≤w := by
    dsimp only [w,volumeWidth,e] at *; omega
  obtain ⟨sa,sb,sd,denom,one⟩ := bounds
  refine ⟨?_,factors ▸ fractionWidth (Nat.mul_pos posA (Nat.mul_pos posD posD)) sb denom,
    unscaled ▸ fractionWidth (Nat.mul_pos posD posD) sb sd,?_⟩
  · rw [first]; exact ⟨by rw [Rat.num_natCast]; exact sa,by rw [Rat.den_natCast]; exact one⟩
  · have eq : ((D:ℚ)*D) = ((D*D:ℕ):ℚ) := (Nat.cast_mul D D).symm
    rw [eq]
    exact ⟨by rw [Rat.num_natCast]; exact sd,by rw [Rat.den_natCast]; exact one⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
