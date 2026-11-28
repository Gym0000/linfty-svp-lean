import LinftySVP.Layered.Impl.Prime.Prepare

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Model
open scoped BigOperators

/-- All denominators are cleared by multiplication with their product. -/
def denominator {n : ℕ} (B : RationalBasis n) : ℕ := ∏ i, ∏ j, (B i j).den

def integers {n : ℕ} (B : RationalBasis n) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (B i j).num * ((denominator B / (B i j).den : ℕ) : ℤ)

theorem denominator_pos {n : ℕ} (B : RationalBasis n) : 0 < denominator B :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (B i j).den_pos

private theorem den_dvd {n : ℕ} (B : RationalBasis n) (i j : Fin n) : (B i j).den ∣ denominator B :=
  (Finset.dvd_prod_of_mem (fun l => (B i l).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun k => ∏ l, (B k l).den) (Finset.mem_univ i))

theorem integer_matrix {n : ℕ} (B : RationalBasis n) :
    (Int.castRingHom ℚ).mapMatrix (integers B) = (denominator B : ℚ) • B := by
  ext i j
  change (((B i j).num * ((denominator B / (B i j).den : ℕ) : ℤ) : ℤ) : ℚ) = _ * B i j
  rw [Int.cast_mul,Int.cast_natCast,Rat.natCast_div _ _ (den_dvd B i j),← Rat.mul_den_eq_num]
  field_simp

/-- The sign in Bird's last iteration disappears in the absolute determinant. -/
theorem bird_value {k : ℕ} (A : Array ℤ) (len : A.size = (k+1)*(k+1)) :
    (((BirdDet.stepEntry (k+1) A)^[k] (BirdDet.get (k+1) A)) 0 0).natAbs =
      (Matrix.ofArray A len).det.natAbs := by
  rw [BirdDet.det_eq_birdDet A len, BirdDet.birdDet_succ]
  simp [Int.natAbs_mul,Int.natAbs_pow]

theorem determinant_ratio {n : ℕ} (B : RationalBasis n) :
    (↑(integers B).det.natAbs : ℚ) = (denominator B : ℚ)^n * |B.det| := by
  have eqn := congrArg Matrix.det (integer_matrix B)
  rw [← RingHom.map_det,Matrix.det_smul,Fintype.card_fin] at eqn
  change ((integers B).det : ℚ) = _ at eqn
  rw [Nat.cast_natAbs,Int.cast_abs,eqn,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (denominator B : ℚ)^n)]

private theorem ceil_fraction (x d : ℕ) (hd : 0 < d) :
    ⌈((x : ℚ)/d)⌉₊ = (x+d-1)/d := by
  apply eq_of_forall_ge_iff
  intro b
  rw [Nat.ceil_le,div_le_iff₀ (by positivity),← Nat.ceilDiv_eq_add_pred_div,ceilDiv_le_iff_le_mul hd]
  exact_mod_cast (show x ≤ b*d ↔ x ≤ d*b by rw [Nat.mul_comm])

/-- The positive-scale branch computes the entire rational target as one
integer numerator and one positive denominator before performing ceil. -/
theorem endpoint_eq {n : ℕ} (B : RationalBasis n) (ell : ℚ) (he : 0 < ell) :
    let top := (9*ell.den)^n * (integers B).det.natAbs * 2^(4*h n)
    let bot := (8*ell.num.natAbs*denominator B)^n
    max 2 ((top+bot-1)/bot) = primeSearchLower B ell := by
  let top := (9*ell.den)^n * (integers B).det.natAbs * 2^(4*h n)
  let bot := (8*ell.num.natAbs*denominator B)^n
  have hd := denominator_pos B
  have hden := ell.den_pos
  have hn : 0 < ell.num := Rat.num_pos.mpr he
  have hnum : 0 < ell.num.natAbs := by omega
  have e : (ell.num.natAbs : ℚ) = ell*ell.den := by
    rw [Nat.cast_natAbs,abs_of_pos hn,← Rat.mul_den_eq_num]
  have eqn : (top : ℚ)/bot = primeTarget B ell := by
    dsimp [top,bot,primeTarget]
    push_cast
    rw [determinant_ratio,e]
    have den : (denominator B : ℚ) ≠ 0 := by positivity
    have ed : (ell.den : ℚ) ≠ 0 := by positivity
    simp only [mul_pow,div_pow]
    field_simp
  change max 2 ((top+bot-1)/bot) = _
  rw [← ceil_fraction _ _ (by (dsimp [bot]; positivity)),eqn]
  rfl

/-- The integer comparison used by the Q/h computation, at every depth. -/
theorem depth_iff {n j : ℕ} (hn : 0 < n) :
    16*n^8*(n+1)*19^j ≤ (n^3+1)*20^j ↔ depthTest n j := by
  unfold depthTest
  rw [div_pow]
  field_simp
  norm_cast

theorem tagged_size {n : ℕ} (B : RationalBasis n) :
    inputSize B = 4*n.size+2+
      ∑ i, ∑ j, (2*(B i j).num.natAbs.size+2*(B i j).den.size+3) := by
  unfold inputSize FasterSVP.GDD26.size FasterSVP.GDD26.encMat FasterSVP.GDD26.encVec
  simp only [List.length_append,List.length_flatten,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,Preprocessing.Encoding.encRat_length,Preprocessing.NatEncoding.encNat_length,Nat.size_eq_bits_len]
  ring

end LinftySVP.Layered.Main.Impl.Prime.Prepare
