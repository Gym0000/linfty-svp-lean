import LinftySVP.Layered.Enumeration.Impl.Amplify.Code
import LinftySVP.Layered.Impl.Basic.Run
import LinftySVP.Implementation.ClosureScaleGridMath
import LinftySVP.Layered.Impl.Merge.InputSize

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm LinftySVP.Layered.Main Main.Model
open FasterSVP.GDD26 (encRat)

theorem square_le_size (a : Input) : a.n*a.n ≤ a.S := by
  have h := Main.Impl.Merge.InputSize.value a
  omega

private theorem inverse_entry_bits (a : Input) (i j : Fin a.n) :
    (encRat (rationalInverse a.B i j)).length ≤ 60*(a.n*a.S) := by
  let D := FasterSVP.GDD26.denLcm a.B
  have dpos : 0 < D := FasterSVP.GDD26.denLcm_pos _
  have den : ∀ i j, (a.B i j).den ∣ D := Matrix.den_dvd_iff.mp (dvd_refl a.B.den)
  have mag : ∀ i j, |(a.B i j : ℝ)| ≤ 2^a.S :=
    fun i j => (Preprocessing.abs_entry_lt_two_pow_size a.B i j).le
  have det := Preprocessing.encRat_det_length_le a.B D a.S dpos den mag
  have adj := Preprocessing.encRat_adjugate_length_le a.B D a.S dpos den mag i j
  have dsize : D.size ≤ a.S+1 := Preprocessing.Encoding.denLcm_size_le _
  have dmul := Nat.mul_le_mul_left a.n dsize
  rw [Nat.mul_add, Nat.mul_one] at dmul
  have sn := square_le_size a
  have npos := a.valid.1
  have s_le := Nat.le_mul_of_pos_left a.S a.valid.1
  have s_pos : 0 < a.S := lt_of_lt_of_le (Nat.mul_pos npos npos) sn
  have n_le := Nat.le_mul_of_pos_right a.n s_pos
  have e : rationalInverse a.B i j = a.B.det⁻¹ * a.B.adjugate i j := by
    rw [rationalInverse_eq,Matrix.inv_def,Ring.inverse_eq_inv]
    rfl
  rw [e]
  have mul := Preprocessing.Encoding.encRat_mul_length_le a.B.det⁻¹ (a.B.adjugate i j)
  rw [Preprocessing.encRat_inv_length] at mul
  have unit : 1 ≤ a.n*a.S := Nat.mul_pos npos s_pos
  omega

private theorem abs_rat_encoding (r : ℚ) : |(r : ℝ)| ≤ 2^(encRat r).length := by
  have eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r).symm
  have n := Nat.lt_size_self r.num.natAbs
  have len : r.num.natAbs.size ≤ (encRat r).length := by
    simp only [Preprocessing.Encoding.encRat_length]
    omega
  rw [eq,abs_div,abs_of_nonneg (show (0 : ℝ) ≤ r.den by positivity)]
  calc
    |(r.num : ℝ)| / (r.den : ℝ) ≤ |(r.num : ℝ)| :=
      div_le_self (abs_nonneg _) (by exact_mod_cast r.den_pos)
    _ ≤ (2 : ℝ)^r.num.natAbs.size := by
      rw [← Int.cast_abs,← Nat.cast_natAbs]
      exact_mod_cast n.le
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) len

private theorem inverse_bound (a : Input) :
    (inverseRowBound a.B : ℝ) ≤ (2 : ℝ)^(61*(a.n*a.S)) := by
  let A := rationalInverse a.B
  have sPos : 0 < a.S := (Nat.mul_pos a.valid.1 a.valid.1).trans_le (square_le_size a)
  have w (i j : Fin a.n) : |(A i j : ℝ)| ≤ 2^(60*(a.n*a.S)) :=
    (abs_rat_encoding _).trans (pow_le_pow_right₀ (by norm_num) (inverse_entry_bits a i j))
  have sb : (inverseRowBound a.B : ℝ) ≤ (a.n : ℝ) * 2^(60*(a.n*a.S)) := by
    have h : inverseRowBound a.B ≤ (a.n : ℚ≥0)*2^(60*(a.n*a.S)) := by
      apply Finset.sup_le
      intro i _
      calc
        _ ≤ ∑ _j : Fin a.n, (2 : ℚ≥0)^(60*(a.n*a.S)) := by
          apply Finset.sum_le_sum
          intro j _
          apply NNRat.coe_le_coe.mp
          change |(A i j : ℚ)| ≤ (2 : ℚ)^(60*(a.n*a.S))
          exact by exact_mod_cast w i j
        _ = _ := by simp
    exact_mod_cast h
  have hpow : a.n ≤ 2^(a.n*a.S) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ sPos))
  calc
    _ ≤ _ := sb
    _ ≤ (2 : ℝ)^(a.n*a.S) * 2^(60*(a.n*a.S)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- The encoded input pays for all entries of the matrix, including zeroes.
Bounding each inverse entry directly avoids an unnecessary extra factor n² in
the scale count. -/
theorem scale_count (a : Input) :
    (scaleGrid a.B a.valid.1).length ≤ 62*(a.n^4*a.S)+1 := by
  let B := a.B
  let g := Implementation.ClosureScaleGridMath.firstAbove B a.valid.1 a.valid.2
  let e := 62*(a.n*a.S)
  let j := a.n^3*e
  have lower : (0 : ℝ) < inverseRowBound B := by
    exact_mod_cast inverseRowBound_pos B a.valid.1 a.valid.2
  have comp : (scaleUpper B a.valid.1 : ℝ)*inverseRowBound B ≤ (2 : ℝ)^e := by
    have s_le := Nat.le_mul_of_pos_left a.S a.valid.1
    calc
      _ ≤ (2 : ℝ)^a.S * (2 : ℝ)^(61*(a.n*a.S)) :=
        mul_le_mul (scaleUpper_le B a.valid.1) (inverse_bound a) lower.le (by positivity)
      _ = (2 : ℝ)^(a.S+61*(a.n*a.S)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by dsimp [e]; omega)
  have growth : (2 : ℝ)^e ≤ (1+eta a.n)^j := by
    rw [show j = a.n^3*e from rfl,pow_mul (1+eta a.n)]
    exact pow_le_pow_left₀ (by norm_num) (ratio_pow_block_ge_two a.n a.valid.1) _
  have hits : (scaleUpper B a.valid.1 : ℚ) ≤ scaleAt B j := by
    have hh : (scaleUpper B a.valid.1 : ℝ) ≤ (inverseRowBound B : ℝ)⁻¹ * (1+eta a.n)^j :=
      (le_inv_mul_iff₀ lower).mpr (by rw [mul_comm]; exact comp.trans growth)
    have be : (scaleLower B : ℝ) = (inverseRowBound B : ℝ)⁻¹ := by simp [scaleLower]
    have bj : (scaleAt B j : ℝ) = (inverseRowBound B : ℝ)⁻¹ * (1+eta a.n)^j := by
      rw [scaleAt,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,rationalEta_eq,be]
    exact_mod_cast (hh.trans_eq bj.symm)
  have above : (scaleUpper B a.valid.1 : ℚ) < scaleAt B (j+1) :=
    hits.trans_lt (Implementation.ClosureScaleGridMath.scaleAt_lt_succ B a.valid.1 a.valid.2 j)
  have le : g ≤ j+1 :=
    (Implementation.ClosureScaleGridMath.firstAbove_le_iff B a.valid.1 a.valid.2 _).mpr above
  rw [Implementation.ClosureScaleGridMath.scaleGrid_length a.B a.valid.1 a.valid.2]
  exact le.trans_eq (by dsimp [j,e]; ring)

theorem seeded_length_bound (a : Input) : (seeded a).length ≤ 136*(a.n^4*a.S) := by
  have hn := a.valid.1
  have pos : 0 < a.S := (Nat.mul_pos hn hn).trans_le (square_le_size a)
  have ln := Main.Impl.Basic.seeded_length a
  have sc := scale_count a
  change (seeded a).length = 6+2*a.n*a.n+2*(scaleGrid a.B a.valid.1).length+2*a.n at ln
  have ln' : 2*a.n*a.n = 2*(a.n*a.n) := by ring
  rw [ln'] at ln
  have sq4 : a.n*a.n ≤ a.n^4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hn (by decide)
  have ss : a.n*a.n ≤ a.n^4*a.S := sq4.trans (Nat.le_mul_of_pos_right _ pos)
  have ns : a.n ≤ a.n^4*a.S := (Nat.le_mul_of_pos_right _ hn).trans ss
  have one : 1 ≤ a.n^4*a.S := hn.trans ns
  omega

end LinftySVP.Layered.Enumeration.Impl.Amplify
