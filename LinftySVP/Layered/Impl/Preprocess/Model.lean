import LinftySVP.Layered.Impl.Gamma.InputSize
import LinftySVP.Preprocessing.BasisEncoding

/-! Geometry available on entry to C5 and on every successful return of the
reduction kernel, including matrices that will fail the column-radius test. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped BigOperators Classical

private theorem formed {a : Input} {ell : ℚ} {g : Gamma a.n} (hg : GammaAt a ell g) :
    2 ≤ g.p ∧ (∀ j, g.u j < g.p) ∧ g.basis = gammaBasis a.B g.p g.u := by
  obtain ⟨p, prime, gen⟩ := hg
  have hp := (primeSearchLower_ge_two a.B ell).trans (primeLoop_range _ _ _ _ _ p prime).1
  have tag := gamma_prime_tag gen
  refine ⟨tag ▸ hp,tag ▸ gamma_digits (by omega) gen,?_⟩
  obtain ⟨_,_,h⟩ := andThen_ok gen
  simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at h
  rw [h]

theorem modulus_ge_two {a : Input} {ell : ℚ} {g : Gamma a.n} (hg : GammaAt a ell g) :
    2 ≤ g.p := (formed hg).1

/-- The diagonal coefficient of the replacement column is a positive gcd
divided by p. This includes the composite moduli admitted by the prime search. -/
theorem gammaBasis_det_ne_zero {n p : ℕ} (B : RationalBasis n) (u : Fin n → ℕ)
    (hb : B.det ≠ 0) (hp : 0 < p) (hu : ∀ j, u j < p) :
    (gammaBasis B p u).det ≠ 0 := by
  cases eq : pivot u with
  | none => simpa only [gammaBasis,eq] using hb
  | some j =>
    let v (k : Fin n) := (((u k : ZMod p) * (u j : ZMod p)⁻¹).val : ℚ)
    let : NeZero p := ⟨hp.ne'⟩
    have uj : u j ≠ 0 := by simpa using List.find?_some eq
    have gcdLt : Nat.gcd (u j) p < p := (Nat.gcd_le_left p (Nat.pos_of_ne_zero uj)).trans_lt (hu j)
    have diag : v j = (Nat.gcd (u j) p : ℚ) := by
      unfold v
      rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt (hu j), ZMod.val_natCast_of_lt gcdLt]
    have hdiag : v j ≠ 0 := by
      rw [diag]
      exact_mod_cast (Nat.gcd_pos_of_pos_right (u j) hp).ne'
    have matrix : gammaBasis B p u =
        B.updateCol j ((p : ℚ)⁻¹ • fun i => ∑ k, v k • B i k) := by
      ext i k
      simp only [gammaBasis,eq,Matrix.updateCol_apply]
      split <;> simp_all [Matrix.mulVec,dotProduct,v,div_eq_mul_inv,mul_comm]
    rw [matrix,Matrix.det_updateCol_smul,Matrix.det_updateCol_sum,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hp.ne')) (mul_ne_zero hdiag hb)

theorem valid_of_reachable {a : Input} {ell : ℚ} {g : Gamma a.n} (hg : GammaAt a ell g) :
    ValidInput g.basis := by
  obtain ⟨hp,hu,eq⟩ := formed hg
  rw [eq]
  exact ⟨a.valid.1,gammaBasis_det_ne_zero _ _ a.valid.2 (by omega) hu⟩

def widthBase (a : Input) := a.n+a.S+payloadBits a+2
def reductionBits (a : Input) := 60 * widthBase a ^ 3

private theorem incoming_size (a : Input) (B : RationalBasis a.n)
    (hw : WordBound a (wordsB B)) : inputSize B ≤ 8 * widthBase a ^ 3 := by
  let x := widthBase a
  have nx : a.n ≤ x := by dsimp [x,widthBase]; omega
  have one : 1 ≤ x := by dsimp [x,widthBase]; omega
  have nsize : a.n.size ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [Gamma.InputSize.size_eq]
  have h : Gamma.InputSize.sumBits (Gamma.InputSize.fractionWords B) ≤
      (2*a.n*a.n)*payloadBits a := by
    unfold Gamma.InputSize.sumBits
    rw [← Gamma.InputSize.fraction_length B]
    have each (q : ℕ) (hq : q ∈ (Gamma.InputSize.fractionWords B).map bits) :
        q ≤ payloadBits a := by
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
      exact hw z (List.mem_cons_of_mem _ hz)
    simpa only [List.length_map,nsmul_eq_mul,Nat.cast_id] using List.sum_le_length_nsmul _ _ each
  have hn : a.n*a.n ≤ x*x := Nat.mul_le_mul nx nx
  have hh : (2*a.n*a.n)*payloadBits a ≤ 2*x^3 := calc
    _ ≤ (2*(x*x))*x := by
      rw [Nat.mul_assoc 2]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (by (dsimp [x,widthBase]; omega))
    _ = _ := by ring
  have hx4 : 4*a.n+2+3*(a.n*a.n) ≤ 4*x^3 := by
    have x3 : x^2 * x = x^3 := by ring
    have n2 : a.n*a.n ≤ x^2 := by simpa [pow_two] using hn
    have hx : 2 ≤ x := by dsimp [x,widthBase]; omega
    have xx : 2*x ≤ x^2 := by simpa [pow_two,mul_comm] using Nat.mul_le_mul_right x hx
    have big := Nat.mul_le_mul_left (x^2) hx
    rw [x3] at big
    omega
  change _ ≤ 8*x^3
  omega

/-- Bounds for reads from the kernel packet before the radius decision. -/
theorem reduction_word (a : Input) {r : Reduction} (spec : ReductionSpec r) {B : RationalBasis a.n}
    (hv : ValidInput B) (hw : WordBound a (wordsB B)) (i j : Fin a.n) {z : ℤ}
    (hz : z ∈ wordsQ (r.select B i j)) : bits z ≤ reductionBits a := by
  let n := a.n
  let s := inputSize B
  let R := r.select B
  have ⟨same,red,gs⟩ := spec B hv
  let M := (reductionFactor n : ℝ) * lambdaN B
  have nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (A4Math.lambdaN_nonneg B)
  have colBound := Preprocessing.sizeReduced_column_bound R red nn gs j
  have lambda := Preprocessing.lambdaN_le_two_pow_size B hv.1 hv.2
  have hpow : (n : ℝ)+1 ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self
  have hn : (n : ℝ) ≤ 2^n := by linarith
  have large : |(R i j : ℝ)| ≤ 2^(2*n+1+3*s) := by
    apply ((abs_coord_le_infNorm (col R j) i).trans (Preprocessing.infNorm_le_euclidean _)).trans
    apply colBound.trans
    change (n : ℝ)*((reductionFactor n : ℝ)*lambdaN B) ≤ _
    simp only [reductionFactor,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    calc
      _ ≤ (2:ℝ)^n * (2 * (2:ℝ)^n * (2:ℝ)^(3*s)) := by
        exact mul_le_mul hn (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num)) lambda
          (A4Math.lambdaN_nonneg B) (by positivity)) (mul_nonneg (by positivity) (A4Math.lambdaN_nonneg B))
          (by positivity)
      _ = _ := by rw [pow_add,pow_add,pow_succ',pow_mul]; ring
  have den := Preprocessing.entry_den_dvd_of_mem_lattice B
    (same ▸ A4Math.col_mem_lattice R j) i
  have h := Preprocessing.encRat_length_le_of_abs_le_pow (R i j) _ _
    (denLcm_pos B) den large
  have d := Preprocessing.Encoding.denLcm_size_le B
  change (denLcm B).size ≤ s+1 at d
  have sz := incoming_size a B hw
  change s ≤ _ at sz
  have ns : n ≤ widthBase a ^ 3 := (show n ≤ widthBase a by unfold n widthBase; omega).trans
    (Nat.le_self_pow (by decide) _)
  have x : 1 ≤ widthBase a ^ 3 := Nat.one_le_pow _ _ (by unfold widthBase; omega)
  rw [Preprocessing.Encoding.encRat_length] at h
  simp only [wordsQ,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl
  · change (R i j).num.natAbs.size ≤ reductionBits a
    unfold reductionBits
    omega
  · change (R i j).den.size ≤ reductionBits a
    unfold reductionBits
    omega

def answer {n : ℕ} (ell : ℚ) (g : Gamma n) (A : RationalBasis n) : List ℤ :=
  if (Superlattice.exactColumnRadius A : ℚ) ≤ fmax n ell then
    answerWords gammaWords (.ok {g with basis := A}) else [-2]

theorem model_ok {a : Input} (r : Reduction) (ell : ℚ) (g : Gamma a.n)
    (hv : ValidInput g.basis) :
    mapC (answerWords gammaWords) (Model.preprocess r a.S ell g) =
      costed (r.cost g.basis + overhead a.n a.S) (answer ell g (r.select g.basis)) := by
  by_cases h : (Superlattice.exactColumnRadius (r.select g.basis) : ℚ) ≤ fmax a.n ell <;>
    simp [preprocess,reduced,hv,h,answer,mapC,costed,answerWords,show Stop.basis.ctorIdx = 1 from rfl]

end LinftySVP.Layered.Main.Impl.Preprocess
