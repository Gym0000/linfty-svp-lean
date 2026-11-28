import LinftySVP.Layered.Main.Obligations
import LinftySVP.Preprocessing.MatrixEncoding

/-! The lattice and word bounds for the successful C4 return. -/

noncomputable section
namespace LinftySVP.Layered.Main
open Algorithm Model Superlattice FasterSVP.GDD26
open scoped BigOperators

private theorem gamma_basis_of_support {n p : ℕ} {B : RationalBasis n} {g : Gamma n}
    (hg : Except.ok g ∈ (gamma B p).value.support) : g.basis = gammaBasis B p g.u := by
  obtain ⟨_, _, h⟩ := andThen_ok hg
  simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at h
  rw [h]

private def normalizedLift {n : ℕ} (p : ℕ) (u : Fin n → ℕ) (j : Fin n) : Fin n → ℤ :=
  fun i => ((u i : ZMod p) * (u j : ZMod p)⁻¹).val

private theorem gamma_basis_of_pivot {n p : ℕ} (B : RationalBasis n) {u : Fin n → ℕ}
    {j : Fin n} (hj : pivot u = some j) :
    gammaBasis B p u = B.updateCol j (generator B p (normalizedLift p u j)) := by
  ext i k
  simp only [gammaBasis, hj, Matrix.updateCol_apply]
  by_cases hk : k = j
  · simp [hk, generator, normalizedLift, div_eq_mul_inv, mul_comm]
  · simp [hk]

private theorem lattice_le_of_columns {n : ℕ} {B : RationalBasis n}
    {H : AddSubgroup (Vec n)} (h : ∀ j, col B j ∈ H) : latticeSubgroup B ≤ H := by
  rintro _ ⟨z, rfl⟩
  rw [latticeMap_eq_sum]
  exact H.sum_mem (fun j _ => H.zsmul_mem (h j) (z j))

private theorem det_update_generator_ne_zero {n p : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (hp : p ≠ 0) (j : Fin n) (v : Fin n → ℤ) (hv : v j = 1) :
    (B.updateCol j (generator B p v)).det ≠ 0 := by
  have hsum : latticeMap B v = fun i => ∑ k, (v k : ℚ) • B i k := by
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [generator, Matrix.det_updateCol_smul, hsum, Matrix.det_updateCol_sum, hv]
  simp only [Int.cast_one, one_smul]
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast hp)) hB

private theorem lattice_update_generator {n p : ℕ} (B : RationalBasis n) (hp : p ≠ 0)
    (j : Fin n) (v : Fin n → ℤ) (hv : v j = 1) :
    latticeSubgroup (B.updateCol j (generator B p v)) = superlattice B p v := by
  let A := B.updateCol j (generator B p v)
  have pivotColumn : col A j = generator B p v := by
    funext i
    exact Matrix.updateCol_self
  have oldColumn {k : Fin n} (hk : k ≠ j) : col A k = col B k := by
    funext i
    exact Matrix.updateCol_ne hk
  have hgen : generator B p v ∈ latticeSubgroup A :=
    pivotColumn ▸ A4Math.col_mem_lattice A j
  apply le_antisymm
  · apply lattice_le_of_columns
    intro k
    by_cases hk : k = j
    · rw [hk, pivotColumn]
      exact generator_mem B p v
    · rw [oldColumn hk]
      exact lattice_le_superlattice B p v (A4Math.col_mem_lattice B k)
  · apply sup_le
    · apply lattice_le_of_columns
      intro k
      by_cases hk : k = j
      · subst k
        have hmul := (latticeSubgroup A).nsmul_mem hgen p
        rw [p_smul_generator B hp, latticeMap_eq_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j), hv, one_zsmul] at hmul
        have hrest : ∑ k ∈ Finset.univ.erase j, v k • col B k ∈ latticeSubgroup A := by
          apply (latticeSubgroup A).sum_mem
          intro k hk
          rw [← oldColumn (Finset.ne_of_mem_erase hk)]
          exact (latticeSubgroup A).zsmul_mem (A4Math.col_mem_lattice A k) (v k)
        simpa only [add_sub_cancel_right] using (latticeSubgroup A).sub_mem hmul hrest
      · rw [← oldColumn hk]
        exact A4Math.col_mem_lattice A k
    · exact AddSubgroup.zmultiples_le.mpr hgen

private theorem superlattice_le_of_red_nsmul {n p : ℕ} [Fact p.Prime]
    (B : RationalBasis n) {u v : Fin n → ℤ} {c : ℕ}
    (h : GFH26a.red (p := p) u = GFH26a.red (c • v)) :
    superlattice B p u ≤ superlattice B p v := by
  rw [superlattice_eq_of_red_eq B u (c • v) h]
  apply sup_le (lattice_le_superlattice B p v)
  rw [AddSubgroup.zmultiples_le]
  have hgen : generator B p (c • v) = c • generator B p v := by
    simp only [generator, map_nsmul, smul_comm ((p : ℚ)⁻¹) c]
  rw [hgen]
  exact (superlattice B p v).nsmul_mem (generator_mem B p v) c

private theorem superlattice_normalizedLift {n p : ℕ} [Fact p.Prime]
    (B : RationalBasis n) (u : Fin n → ℕ) (j : Fin n) (hj : (u j : ZMod p) ≠ 0) :
    superlattice B p (normalizedLift p u j) = superlattice B p (fun i => (u i : ℤ)) := by
  let c := ((u j : ZMod p)⁻¹).val
  have hred (i : Fin n) : GFH26a.red (p := p) (normalizedLift p u j) i =
      (u i : ZMod p) * (u j : ZMod p)⁻¹ := by
    change (((((u i : ZMod p) * (u j : ZMod p)⁻¹).val : ℕ) : ℤ) : ZMod p) = _
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have huRed (i : Fin n) : GFH26a.red (p := p) (fun k => (u k : ℤ)) i = (u i : ZMod p) := by
    change (((u i : ℕ) : ℤ) : ZMod p) = _
    rw [Int.cast_natCast]
  apply le_antisymm
  · apply superlattice_le_of_red_nsmul B (c := c)
    rw [map_nsmul]
    funext i
    simp only [Pi.smul_apply, hred, huRed, nsmul_eq_mul]
    rw [show (c : ZMod p) = (u j : ZMod p)⁻¹ from ZMod.natCast_zmod_val _]
    exact mul_comm _ _
  · apply superlattice_le_of_red_nsmul B (c := u j)
    rw [map_nsmul]
    funext i
    simp only [Pi.smul_apply, hred, huRed, nsmul_eq_mul]
    rw [mul_left_comm, mul_inv_cancel₀ hj, mul_one]

private theorem gamma_basis_span {n p : ℕ} (B : RationalBasis n) (hB : B.det ≠ 0)
    (prime : p.Prime) (u : Fin n → ℕ) (hu : ∀ i, u i < p) :
    (gammaBasis B p u).det ≠ 0 ∧
      latticeSubgroup (gammaBasis B p u) = superlattice B p (fun i => (u i : ℤ)) := by
  let : Fact p.Prime := ⟨prime⟩
  cases hpivot : pivot u with
  | none =>
      have hzero : (fun i => (u i : ℤ)) = 0 := by
        funext i
        simpa using List.find?_eq_none.mp hpivot i (by simp)
      rw [gammaBasis, hpivot, hzero, superlattice, generator, map_zero, smul_zero,
        AddSubgroup.zmultiples_zero_eq_bot, sup_bot_eq]
      exact ⟨hB, rfl⟩
  | some j =>
      have hj : (u j : ZMod p) ≠ 0 := by
        have hn : u j ≠ 0 := by simpa using List.find?_some hpivot
        intro h
        exact hn (by simpa [ZMod.val_natCast_of_lt (hu j)] using congrArg ZMod.val h)
      have hv : normalizedLift p u j j = 1 := by
        unfold normalizedLift
        rw [mul_inv_cancel₀ hj, ZMod.val_one'' prime.ne_one]
        rfl
      rw [gamma_basis_of_pivot B hpivot]
      exact ⟨det_update_generator_ne_zero B hB prime.ne_zero j _ hv,
        (lattice_update_generator B prime.ne_zero j _ hv).trans (superlattice_normalizedLift B u j hj)⟩

theorem gammaSpan_holds : GammaSpan := by
  rintro a ell _ g ⟨p, _, hg⟩ prime
  rw [gamma_prime_tag hg] at prime ⊢
  rw [gamma_basis_of_support hg]
  exact gamma_basis_span a.B a.valid.2 prime g.u (gamma_digits prime.pos hg)

/-- Dividing by `p` cancels the bound on the magnitude of a lifted digit. -/
private theorem generator_abs_le {n p : ℕ} (B : RationalBasis n) (hp : 0 < p)
    (v : Fin n → ℤ) (hv : ∀ j, (v j).natAbs ≤ p) (i : Fin n) :
    |(generator B p v i : ℝ)| ≤ (2 : ℝ) ^ (inputSize B + n) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have heq : (generator B p v i : ℝ) = (∑ j, (B i j : ℝ) * (v j : ℝ)) / p := by
    simp [generator, Matrix.mulVec, dotProduct, div_eq_mul_inv, mul_comm]
  rw [heq, abs_div, abs_of_pos hpR, div_le_iff₀ hpR, pow_add]
  calc
    |∑ j, (B i j : ℝ) * (v j : ℝ)| ≤ ∑ j, |(B i j : ℝ) * (v j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ inputSize B * p := by
      apply Finset.sum_le_sum
      intro j _
      have h : ((v j).natAbs : ℝ) ≤ (p : ℝ) := by exact_mod_cast hv j
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      rw [abs_mul]
      exact mul_le_mul (Preprocessing.abs_entry_lt_two_pow_size B i j).le h (abs_nonneg _) (by positivity)
    _ = ((2 : ℝ) ^ inputSize B * n) * p := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hpR.le

private theorem generator_encoding_bound {n p : ℕ} (B : RationalBasis n) (hp : 0 < p)
    (v : Fin n → ℤ) (hv : ∀ j, (v j).natAbs ≤ p) (i : Fin n) :
    (encRat (generator B p v i)).length ≤
      2 * (inputSize B + n) + 4 * (inputSize B + 1 + p.size) + 3 := by
  have hden : (generator B p v i).den ∣ p * denLcm B := by
    change ((p : ℚ)⁻¹ * latticeMap B v i).den ∣ _
    apply (Rat.mul_den_dvd _ _).trans
    rw [Rat.inv_natCast_den_of_pos hp]
    exact Nat.mul_dvd_mul (dvd_refl p) (Preprocessing.entry_den_dvd_of_mem_lattice B ⟨v, rfl⟩ i)
  have hsize := Preprocessing.Encoding.natSize_mul_le p (denLcm B)
  have hdenSize := Preprocessing.Encoding.denLcm_size_le B
  change (denLcm B).size ≤ inputSize B + 1 at hdenSize
  have henc := Preprocessing.encRat_length_le_of_abs_le_pow _ _ _
    (Nat.mul_pos hp (denLcm_pos B)) hden (generator_abs_le B hp v hv i)
  omega

private theorem gamma_basis_encoding_bound {n p : ℕ} (B : RationalBasis n) (hp : 0 < p)
    (u : Fin n → ℕ) (i j : Fin n) :
    (encRat (gammaBasis B p u i j)).length ≤
      2 * (inputSize B + n) + 4 * (inputSize B + 1 + p.size) + 3 := by
  have original := Preprocessing.matrix_entry_encoding_length_le B i j
  have hentry : (encRat (B i j)).length ≤
      2 * (inputSize B + n) + 4 * (inputSize B + 1 + p.size) + 3 := by
    change (encRat (B i j)).length ≤ inputSize B at original
    omega
  cases hpivot : pivot u with
  | none => simpa only [gammaBasis, hpivot] using hentry
  | some k =>
      rw [gamma_basis_of_pivot B hpivot, Matrix.updateCol_apply]
      split
      · let : NeZero p := ⟨hp.ne'⟩
        exact generator_encoding_bound B hp (normalizedLift p u k) (fun l => (ZMod.val_lt _).le) i
      · exact hentry

private theorem bits_of_rat_word {q : ℚ} {z : ℤ} (hz : z ∈ wordsQ q) :
    2 * bits z + 3 ≤ (encRat q).length := by
  simp only [wordsQ, List.mem_cons, List.mem_nil_iff, or_false] at hz
  rw [Preprocessing.Encoding.encRat_length]
  rcases hz with rfl | rfl
  · change 2 * q.num.natAbs.size + 3 ≤ _
    omega
  · change 2 * q.den.size + 3 ≤ _
    omega

theorem gammaWordsBound_holds : GammaWordsBound := by
  rintro a ell he g ⟨p, hp, hg⟩ z hz
  have hpSize := prime_bits a he hp
  have hpRange := (primeLoop_range _ _ _ _ _ p hp).1
  have hpLower := primeSearchLower_ge_two a.B ell
  let K := a.n + 3 * a.S + 2 * primeBits a + 2
  have hK : K ≤ payloadBits a := by
    have hBoot : a.n ≤ bootstrapBits a.n a.S := by unfold bootstrapBits; omega
    have hMesh : 2 * primeBits a ≤ meshBits a := by unfold meshBits; omega
    unfold K payloadBits
    omega
  refine Nat.le_trans ?_ hK
  simp only [gammaWords, List.mem_cons, List.mem_append] at hz
  rcases hz with rfl | hDigit | hBasis
  · rw [gamma_prime_tag hg]
    change p.size ≤ K
    dsimp only [K]
    omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hDigit
    have hDigitSize := Nat.size_le_size (gamma_digits (by omega) hg i).le
    change (g.u i).size ≤ K
    dsimp only [K]
    omega
  · simp only [wordsB, List.mem_cons] at hBasis
    rcases hBasis with rfl | hEntry
    · have hDim : a.n.size ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
      change a.n.size ≤ K
      dsimp only [K]
      omega
    · obtain ⟨row, hrow, hWord⟩ := List.mem_flatten.mp hEntry
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      obtain ⟨entry, hentry, hWord⟩ := List.mem_flatten.mp hWord
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hentry
      rw [gamma_basis_of_support hg] at hWord
      have h := (bits_of_rat_word hWord).trans (gamma_basis_encoding_bound a.B (by omega) g.u i j)
      change 2 * bits z + 3 ≤ 2 * (a.S + a.n) + 4 * (a.S + 1 + p.size) + 3 at h
      dsimp only [K]
      omega

end LinftySVP.Layered.Main
