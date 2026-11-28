import LinftySVP.Preprocessing.Encoding
import LinftySVP.Preprocessing.Geometry

/-!
# Exact preprocessing representations: BasisEncoding

Mathematical proof adaptation from FasterSVP commit
`d8186b6ad658de94fc5fc63c4c8027f9c1525904`, A4ProgramBounds.lean
(no old program or boundary definitions).
Only the frozen rational encodings and mathematical definitions are imported.
The original program/library modules and their unverified implementation chains
are NOT imported. These are bit-length estimates, not runtime certificates.
-/

noncomputable section
namespace LinftySVP.Preprocessing

open FasterSVP.GDD26

variable {m d n : ℕ}

theorem abs_entry_lt_two_pow_size {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (r : Fin m) (j : Fin d) : |(A r j : ℝ)| < (2 : ℝ) ^ size A := by
  have hentry : (encRat (A r j)).length ≤ size A := by
    rw [Encoding.size_eq_sum]
    have hrow : (encRat (A r j)).length ≤ ∑ c : Fin d, (encRat (A r c)).length :=
      Finset.single_le_sum (f := fun c : Fin d => (encRat (A r c)).length)
        (fun c _ => Nat.zero_le _) (Finset.mem_univ j)
    have hsum : (∑ c : Fin d, (encRat (A r c)).length) ≤
        ∑ a : Fin m, ∑ c : Fin d, (encRat (A a c)).length :=
      Finset.single_le_sum (f := fun a : Fin m => ∑ c : Fin d, (encRat (A a c)).length)
        (fun a _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have hbits : (A r j).num.natAbs.size ≤ size A := by
    rw [Encoding.encRat_length] at hentry
    omega
  have hq : |(A r j : ℝ)| ≤ ((A r j).num.natAbs : ℝ) := by
    have he : ((A r j).num : ℝ) = (A r j : ℝ) * (A r j).den := by
      exact_mod_cast (Rat.mul_den_eq_num (A r j)).symm
    have habs : (((A r j).num.natAbs : ℕ) : ℝ) =
        |(A r j : ℝ)| * (A r j).den := by
      simp only [Nat.cast_natAbs, Int.cast_abs, he, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (A r j).den : (0 : ℝ) ≤ (A r j).den)]
    rw [habs]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (A r j).den_pos)
  exact hq.trans_lt (by exact_mod_cast (Nat.size_le.mp hbits))

theorem lambdaN_le_two_pow_size {n : ℕ} (B0 : Matrix (Fin n) (Fin n) ℚ)
    (hnpos : 1 ≤ n) (hB0 : B0.det ≠ 0) :
    lambdaN B0 ≤ (2 : ℝ) ^ (3 * size B0) := by
  have hn : n ≤ size B0 := Encoding.basis_dim_le_size B0
  have hnPow : (n : ℝ) ≤ (2 : ℝ) ^ size B0 := by
    exact_mod_cast hn.trans (Nat.le_of_lt (Nat.lt_two_pow_self : size B0 < 2 ^ size B0))
  have hcol (j : Fin n) : FasterSVP.GDD26.norm (col B0 j) ≤ (n : ℝ) * (2 : ℝ) ^ size B0 := by
    have hsq : ((normSq (col B0 j) : ℚ) : ℝ) ≤
        (n : ℝ) * ((2 : ℝ) ^ size B0) ^ 2 := by
      change ((∑ r : Fin n, (B0 r j) ^ 2 : ℚ) : ℝ) ≤ _
      push_cast
      calc
        (∑ r : Fin n, (B0 r j : ℝ) ^ 2) ≤ ∑ _r : Fin n, ((2 : ℝ) ^ size B0) ^ 2 := by
          apply Finset.sum_le_sum
          intro r _
          exact (sq_abs (B0 r j : ℝ)) ▸
            pow_le_pow_left₀ (abs_nonneg _) (abs_entry_lt_two_pow_size B0 r j).le 2
        _ = _ := by simp
    by_cases hn0 : n = 0
    · exact Fin.elim0 (hn0 ▸ j)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    unfold FasterSVP.GDD26.norm
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, hsq.trans ?_⟩
    nlinarith
  have hmin : lambdaN B0 ≤ ∑ j : Fin n, FasterSVP.GDD26.norm (col B0 j) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨v, _, _, hr⟩
      exact (Real.sqrt_nonneg _).trans (hr ⟨0, by omega⟩)
    · refine ⟨col B0, A4Math.col_mem_lattice B0,
        Matrix.linearIndependent_cols_of_det_ne_zero hB0, ?_⟩
      intro j
      exact Finset.single_le_sum (f := fun i : Fin n => FasterSVP.GDD26.norm (col B0 i))
        (fun i _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  calc
    lambdaN B0 ≤ ∑ j : Fin n, FasterSVP.GDD26.norm (col B0 j) := hmin
    _ ≤ ∑ _j : Fin n, (n : ℝ) * (2 : ℝ) ^ size B0 :=
      Finset.sum_le_sum fun j _ => hcol j
    _ = (n : ℝ) * n * (2 : ℝ) ^ size B0 := by simp; ring
    _ ≤ ((2 : ℝ) ^ size B0) * ((2 : ℝ) ^ size B0) * (2 : ℝ) ^ size B0 := by
      gcongr
    _ = (2 : ℝ) ^ (3 * size B0) := by
      rw [show 3 * size B0 = size B0 + size B0 + size B0 by omega]
      simp only [pow_add]

theorem entry_den_dvd_of_mem_lattice {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) {v : Fin m → ℚ}
    (hv : v ∈ FasterSVP.GDD26.lattice A) (r : Fin m) : (v r).den ∣ denLcm A := by
  obtain ⟨z, rfl⟩ := hv
  change (∑ j, A r j * (z j : ℚ)).den ∣ denLcm A
  have hentry (j : Fin d) : (A r j * (z j : ℚ)).den ∣ denLcm A := by
    have h := Rat.mul_den_dvd (A r j) (z j : ℚ)
    simp only [Rat.den_intCast, mul_one] at h
    exact h.trans (Matrix.den_dvd_iff.mp (dvd_refl A.den) r j)
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hentry j) ih)

theorem denLcm_eq_of_sameLattice {m d : ℕ}
    {A B : Matrix (Fin m) (Fin d) ℚ} (h : SameLattice A B) :
    denLcm A = denLcm B := by
  apply Nat.dvd_antisymm
  · apply Matrix.den_dvd_iff.mpr
    intro r j
    exact entry_den_dvd_of_mem_lattice B
      (h ▸ A4Math.col_mem_lattice A j) r
  · apply Matrix.den_dvd_iff.mpr
    intro r j
    exact entry_den_dvd_of_mem_lattice A
      (h.symm ▸ A4Math.col_mem_lattice B j) r

theorem encRat_length_le_of_abs_le_pow (q : ℚ) (D b : ℕ)
    (hD : 0 < D) (hden : q.den ∣ D) (hq : |(q : ℝ)| ≤ (2 : ℝ) ^ b) :
    (encRat q).length ≤ 2 * b + 4 * D.size + 3 := by
  have hdenle : q.den ≤ D := Nat.le_of_dvd hD hden
  have hdenbits : q.den.size ≤ D.size := Nat.size_le_size hdenle
  have hnum : (q.num.natAbs : ℝ) = |(q : ℝ)| * (q.den : ℝ) := by
    have he : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
      exact_mod_cast (Rat.mul_den_eq_num q).symm
    calc
      (q.num.natAbs : ℝ) = |(q.num : ℝ)| := by
        simp only [Nat.cast_natAbs, Int.cast_abs]
      _ = |(q : ℝ)| * (q.den : ℝ) := by
        rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℝ) ≤ q.den)]
  have hmag : (q.num.natAbs : ℝ) < (2 : ℝ) ^ (b + D.size) := by
    rw [hnum, pow_add]
    calc
      |(q : ℝ)| * (q.den : ℝ) ≤ (2 : ℝ) ^ b * D :=
        mul_le_mul hq (by exact_mod_cast hdenle) (Nat.cast_nonneg _)
          (by positivity)
      _ < (2 : ℝ) ^ b * 2 ^ D.size :=
        mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_size_self D) (by positivity)
  have hnumbits : q.num.natAbs.size ≤ b + D.size :=
    Nat.size_le.mpr (by exact_mod_cast hmag)
  rw [Encoding.encRat_length]
  omega

theorem size_le_of_entry_bound {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ)
    (D b : ℕ) (hD : 0 < D) (hden : ∀ r j, (A r j).den ∣ D)
    (hmag : ∀ r j, |(A r j : ℝ)| ≤ (2 : ℝ) ^ b) :
    size A ≤ (encNat m).length + (encNat d).length +
      m * d * (2 * b + 4 * D.size + 3) := by
  rw [Encoding.size_eq_sum]
  apply Nat.add_le_add_left
  calc
    (∑ r : Fin m, ∑ j : Fin d, (encRat (A r j)).length) ≤
        ∑ _r : Fin m, ∑ _j : Fin d, (2 * b + 4 * D.size + 3) := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.sum_le_sum fun j _ =>
        encRat_length_le_of_abs_le_pow (A r j) D b hD (hden r j) (hmag r j)
    _ = m * d * (2 * b + 4 * D.size + 3) := by simp [Nat.mul_assoc]

theorem size_le_of_sameLattice_entry_bound {n : ℕ}
    (B0 B : Matrix (Fin n) (Fin n) ℚ) (h : SameLattice B B0) (b : ℕ)
    (hmag : ∀ r j, |(B r j : ℝ)| ≤ (2 : ℝ) ^ b) :
    size B ≤ 2 * (encNat n).length + n * n * (2 * b + 4 * (size B0 + 1) + 3) := by
  have hden : ∀ r j, (B r j).den ∣ denLcm B0 := by
    intro r j
    exact entry_den_dvd_of_mem_lattice B0 (h ▸ A4Math.col_mem_lattice B j) r
  have hsize := size_le_of_entry_bound B (denLcm B0) b (denLcm_pos B0) hden hmag
  have hbits := Encoding.denLcm_size_le B0
  nlinarith

theorem size_polynomial_of_sameLattice_entry_bound {n : ℕ}
    (B0 B : Matrix (Fin n) (Fin n) ℚ) (hn : 1 ≤ n)
    (h : SameLattice B B0) (a e : ℕ)
    (hmag : ∀ r j, |(B r j : ℝ)| ≤ (2 : ℝ) ^ (a * (size B0) ^ e)) :
    size B ≤ (2 * a + 17) * (size B0) ^ (e + 3) := by
  let s := size B0
  have hns : n ≤ s := Encoding.basis_dim_le_size B0
  have hs : 1 ≤ s := hn.trans hns
  have hnat : (encNat n).length ≤ 2 * s + 1 :=
    (Encoding.encNat_length_le_value n).trans (by omega)
  have hbase := size_le_of_sameLattice_entry_bound B0 B h (a * s ^ e) hmag
  have hpow : s ^ e ≤ s ^ (e + 1) := Nat.pow_le_pow_right hs (by omega)
  have hsPow : s ≤ s ^ (e + 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ e + 1)
  have hterm : 2 * (a * s ^ e) + 4 * (s + 1) + 3 ≤
      (2 * a + 11) * s ^ (e + 1) := by
    have := Nat.mul_le_mul_left (2 * a) hpow
    nlinarith
  have hdim : n * n ≤ s * s := Nat.mul_le_mul hns hns
  have hproduct := Nat.mul_le_mul hdim hterm
  have hidentity : s * s * ((2 * a + 11) * s ^ (e + 1)) =
      (2 * a + 11) * s ^ (e + 3) := by
    rw [show e + 3 = (e + 1) + 2 by omega]
    simp only [pow_add, pow_one, pow_two]
    ring
  rw [hidentity] at hproduct
  have hsPow' : s ≤ s ^ (e + 3) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (by omega : 1 ≤ e + 3)
  change size B ≤ (2 * a + 17) * s ^ (e + 3)
  change size B ≤ 2 * (encNat n).length + n * n *
    (2 * (a * s ^ e) + 4 * (s + 1) + 3) at hbase
  nlinarith

end LinftySVP.Preprocessing
