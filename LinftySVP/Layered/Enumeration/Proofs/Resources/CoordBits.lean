import LinftySVP.Layered.Enumeration.Assembly.Exports
import LinftySVP.Preprocessing.MatrixEncoding

/-! # Integer basis coordinates of a lattice vector with bounded words

For `x ∈ lattice a.B` whose numerator/denominator words have at most
`payloadBits a` bits, every integer coordinate `coord a.B x i` has at most
`n² + n(S + P) + n(S + 1) + 1 ≤ stdWidth a` bits (Cramer's rule, Hadamard-free
permutation bound `abs_det_le_two_pow`, and `|det B| ≥ 1 / (denLcm B)^n`). -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Resources

open Algorithm LinftySVP.Layered.Main FasterSVP.GDD26

/-- Cramer's rule for an integer combination of the columns. -/
theorem det_mul_coord {n : ℕ} (B : RationalBasis n) (z : Fin n → ℤ) (i : Fin n) :
    B.det * (z i : ℚ) = (B.updateCol i (B.mulVec (fun j => (z j : ℚ)))).det := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp

theorem natAbs_num_eq (q : ℚ) : (q.num.natAbs : ℝ) = |(q : ℝ)| * (q.den : ℝ) := by
  have he : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
    exact_mod_cast (Rat.mul_den_eq_num q).symm
  calc
    (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
    _ = |(q : ℝ)| * (q.den : ℝ) := by
      rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]

/-- A rational is at most `2 ^ (bits of its numerator)` in absolute value. -/
theorem abs_rat_le_two_pow (q : ℚ) {b : ℕ} (hb : q.num.natAbs.size ≤ b) :
    |(q : ℝ)| ≤ (2 : ℝ) ^ b := by
  have h1 : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
    rw [natAbs_num_eq]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast q.den_pos)
  have h2 : (q.num.natAbs : ℝ) ≤ (2 : ℝ) ^ b := by
    have := (Nat.lt_size_self q.num.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hb)
    exact_mod_cast this
  exact h1.trans h2

/-- A nonzero rational whose denominator divides `E` has absolute value `≥ 1/E`. -/
theorem one_le_abs_mul_of_den_dvd (q : ℚ) (hq : q ≠ 0) (E : ℕ) (hE : 0 < E)
    (hden : q.den ∣ E) : (1 : ℝ) ≤ |(q : ℝ)| * (E : ℝ) := by
  have hnum : 1 ≤ q.num.natAbs := by
    have : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    omega
  have hle : (q.den : ℝ) ≤ E := by exact_mod_cast Nat.le_of_dvd hE hden
  have h1 : (1 : ℝ) ≤ |(q : ℝ)| * (q.den : ℝ) := by
    rw [← natAbs_num_eq]; exact_mod_cast hnum
  exact h1.trans (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

theorem entry_natAbs_size_le {n : ℕ} (B : RationalBasis n) (r c : Fin n) :
    (B r c).num.natAbs.size ≤ size B := by
  have hrow : (encRat (B r c)).length ≤ ∑ j : Fin n, (encRat (B r j)).length :=
    Finset.single_le_sum (f := fun j => (encRat (B r j)).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have hall : (∑ j : Fin n, (encRat (B r j)).length) ≤
      ∑ i : Fin n, ∑ j : Fin n, (encRat (B i j)).length :=
    Finset.single_le_sum (f := fun i => ∑ j : Fin n, (encRat (B i j)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have hs := Preprocessing.Encoding.size_eq_sum B
  have he := Preprocessing.Encoding.encRat_length (B r c)
  omega

theorem num_mem_wordsV {n : ℕ} (x : Vec n) (r : Fin n) : (x r).num ∈ Model.wordsV x := by
  simp only [Model.wordsV, List.mem_flatten]
  exact ⟨Model.wordsQ (x r), List.mem_ofFn.mpr ⟨r, rfl⟩, by simp [Model.wordsQ]⟩

/-- The raw Cramer bound on integer coordinates. -/
theorem coord_bits_raw (a : Input) (x : Vec a.n) (hx : x ∈ lattice a.B)
    (hw : WordBound a (Model.wordsV x)) (i : Fin a.n) :
    bits (coord a.B x i) ≤
      a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1) + 1 := by
  have hB : a.B.det ≠ 0 := a.valid.2
  have hzx : a.B.mulVec (fun j => (coord a.B x j : ℚ)) = x := by
    have := latticeMap_coord_pub hB hx
    simpa only [latticeMap_apply] using this
  have hcr := det_mul_coord a.B (coord a.B x) i
  rw [hzx] at hcr
  have hS : size a.B = a.S := rfl
  -- entry bound for the updated matrix
  have hmag : ∀ r c, |((a.B.updateCol i x) r c : ℝ)| ≤ (2 : ℝ) ^ (a.S + payloadBits a) := by
    intro r c
    by_cases hc : c = i
    · subst hc
      simp only [Matrix.updateCol_self]
      apply abs_rat_le_two_pow
      have := hw _ (num_mem_wordsV x r)
      simp only [bits, FasterSVP.RAM.bits] at this
      omega
    · rw [Matrix.updateCol_ne hc]
      apply abs_rat_le_two_pow
      have := entry_natAbs_size_le a.B r c
      omega
  have hdet := Preprocessing.abs_det_le_two_pow (a.B.updateCol i x) (a.S + payloadBits a) hmag
  -- lower bound for |det B|
  have hDpos : 0 < denLcm a.B := denLcm_pos a.B
  have hDden : ∀ r c, (a.B r c).den ∣ denLcm a.B :=
    fun r c => Matrix.den_dvd_iff.mp (dvd_refl a.B.den) r c
  have hdetden := Preprocessing.det_den_dvd_pow a.B (denLcm a.B) hDden
  have hlow := one_le_abs_mul_of_den_dvd a.B.det hB (denLcm a.B ^ a.n) (pow_pos hDpos a.n) hdetden
  have hDsize : (denLcm a.B).size ≤ a.S + 1 := Preprocessing.Encoding.denLcm_size_le a.B
  have hDle : (denLcm a.B : ℝ) ≤ (2 : ℝ) ^ (a.S + 1) := by
    have := (Nat.lt_size_self (denLcm a.B)).le.trans (Nat.pow_le_pow_right (by decide) hDsize)
    exact_mod_cast this
  have hDn : ((denLcm a.B ^ a.n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a.n * (a.S + 1)) := by
    rw [Nat.cast_pow, pow_mul']
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hDle a.n
  -- combine
  have hz : |((coord a.B x i : ℚ) : ℝ)| ≤
      (2 : ℝ) ^ (a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1)) := by
    have heq : |((a.B.det : ℚ) : ℝ)| * |((coord a.B x i : ℚ) : ℝ)| =
        |(((a.B.updateCol i x).det : ℚ) : ℝ)| := by
      rw [← abs_mul, ← Rat.cast_mul, hcr]
    calc
      |((coord a.B x i : ℚ) : ℝ)| ≤ |((coord a.B x i : ℚ) : ℝ)| *
          (|((a.B.det : ℚ) : ℝ)| * ((denLcm a.B ^ a.n : ℕ) : ℝ)) :=
        le_mul_of_one_le_right (abs_nonneg ((coord a.B x i : ℚ) : ℝ)) hlow
      _ = (|((a.B.det : ℚ) : ℝ)| * |((coord a.B x i : ℚ) : ℝ)|) *
          ((denLcm a.B ^ a.n : ℕ) : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (a.n * a.n + a.n * (a.S + payloadBits a)) * (2 : ℝ) ^ (a.n * (a.S + 1)) := by
        rw [heq]
        exact mul_le_mul hdet hDn (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add]
  have hnat : ((coord a.B x i).natAbs : ℝ) ≤
      (2 : ℝ) ^ (a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1)) := by
    have : ((coord a.B x i).natAbs : ℝ) = |((coord a.B x i : ℚ) : ℝ)| := by
      simp only [Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [this]; exact hz
  have h2 : (coord a.B x i).natAbs ≤
      2 ^ (a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1)) := by exact_mod_cast hnat
  simp only [bits, FasterSVP.RAM.bits]
  exact Nat.size_le.mpr (h2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))

theorem raw_le_stdWidth (a : Input) :
    a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1) + 1 ≤ stdWidth a := by
  set b := a.n + a.S + payloadBits a + 2
  have h2 : a.n * a.n + a.n * (a.S + payloadBits a) + a.n * (a.S + 1) + 1 ≤ b ^ 2 := by
    simp only [b, sq]; nlinarith
  have h6 : b ^ 2 ≤ b ^ 6 := Nat.pow_le_pow_right (by (simp only [b]; omega)) (by decide)
  unfold stdWidth
  exact h2.trans (h6.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem coord_bits_le_stdWidth (a : Input) (x : Vec a.n) (hx : x ∈ lattice a.B)
    (hw : WordBound a (Model.wordsV x)) (i : Fin a.n) :
    bits (coord a.B x i) ≤ stdWidth a :=
  (coord_bits_raw a x hx hw i).trans (raw_le_stdWidth a)

end LinftySVP.Layered.Enumeration.Resources
