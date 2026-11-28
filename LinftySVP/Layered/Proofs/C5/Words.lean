import LinftySVP.Layered.Main.Obligations
import LinftySVP.Layered.Proofs.C5.Arithmetic
import LinftySVP.Preprocessing.BasisEncoding

/-! The C5 packet bound is universal in the conforming selector. Denominators
come from the actual incoming Γ record, magnitudes from the passed Fmax test. -/

namespace LinftySVP.Layered.Main.C5
open Algorithm Model FasterSVP.GDD26 Preprocessing

/-- GDD26 Alg. 2, C4 pivot column. One common denominator divides p times
the original input denominator, also for composite p and the empty pivot. -/
theorem reachable_denominator (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1)
    (g : Gamma a.n) (hg : GammaAt a ell g) :
    ∃ D : ℕ, 0 < D ∧ D.size ≤ a.S + primeBits a + 1 ∧ denLcm g.basis ∣ D := by
  classical
  obtain ⟨p,hp,gen⟩ := hg
  have pos : 0 < p := lt_of_lt_of_le (by have := primeSearchLower_ge_two a.B ell; omega)
    (primeLoop_range _ _ _ _ _ p hp).1
  have formed : g.basis = gammaBasis a.B p g.u := by
    obtain ⟨_,_,ret⟩ := andThen_ok gen
    simp only [costed_value, PMF.mem_support_pure_iff, Except.ok.injEq] at ret
    rw [ret]
  refine ⟨p*denLcm a.B, Nat.mul_pos pos (denLcm_pos _), ?_, ?_⟩
  · have h₁ := Encoding.natSize_mul_le p (denLcm a.B)
    have h₂ := Encoding.denLcm_size_le a.B
    have h₃ := prime_bits a he hp
    change (denLcm a.B).size ≤ a.S+1 at h₂
    omega
  rw [formed]
  apply Matrix.den_dvd_iff.mpr
  intro i j
  have base := (Matrix.den_dvd_iff.mp (dvd_refl a.B.den) i j).trans
    (dvd_mul_left (denLcm a.B) p)
  cases hk : pivot g.u with
  | none => simpa [gammaBasis,hk] using base
  | some k =>
    simp only [gammaBasis,hk]
    split
    · let v : Coeff a.n := fun l => ((g.u l : ZMod p) * (g.u k : ZMod p)⁻¹).val
      change ((position a.B v i) / (p : ℚ)).den ∣ _
      rw [div_eq_inv_mul]
      apply (Rat.mul_den_dvd _ _).trans
      rw [Rat.inv_natCast_den_of_pos pos]
      exact Nat.mul_dvd_mul (dvd_refl p) (entry_den_dvd_of_mem_lattice a.B ⟨v,rfl⟩ i)
    · exact base

/-- GDD26 Eq. (cell-radius), Alg. 2. Every individual entry is bounded by
the successful column-radius test on the actual scale. -/
theorem radius_magnitude (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1)
    (B : RationalBasis a.n) (pass : (Superlattice.exactColumnRadius B : ℚ) ≤ fmax a.n ell)
    (i j : Fin a.n) : |(B i j : ℝ)| ≤ 2^(candidateEncodingBound a.B + 10*(a.n+1)+8) := by
  have colBound : |(B i j : ℝ)| ≤ columnRadius B :=
    (abs_coord_le_infNorm (col B j) i).trans
      (Finset.single_le_sum (f := fun l => infNorm (col B l))
        (fun l _ => infNorm_nonneg _) (Finset.mem_univ j))
  have tested : (Superlattice.exactColumnRadius B : ℝ) ≤ (fmax a.n ell : ℝ) := by exact_mod_cast pass
  rw [Superlattice.exactColumnRadius_eq, fmax_default] at tested
  push_cast at tested
  have enc : (encRat ell).length ≤ candidateEncodingBound a.B := scaleGrid_encoding_polynomial _ _ _ he
  rw [Encoding.encRat_length] at enc
  have ep : 0 ≤ (ell : ℝ) := by exact_mod_cast (scaleGrid_positive a.B a.valid.1 a.valid.2 he).le
  have mag : (ell : ℝ) ≤ 2^candidateEncodingBound a.B := by
    calc
      _ ≤ (ell : ℝ)*ell.den := le_mul_of_one_le_right ep (by exact_mod_cast ell.den_pos)
      _ = (ell.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num ell
      _ ≤ (ell.num.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]; exact le_abs_self _
      _ ≤ _ := by exact_mod_cast (Nat.size_le.mp (by omega)).le
  have big : (a.n : ℝ)+1 ≤ 2^a.n := by exact_mod_cast Nat.lt_two_pow_self
  have dim : (a.n : ℝ) ≤ 2^a.n := by linarith
  apply (colBound.trans tested).trans
  calc
    _ ≤ 4*((2:ℝ)^a.n)^3*(2*(2^a.n))*2^candidateEncodingBound a.B := by gcongr
    _ = 2^(3+4*a.n+candidateEncodingBound a.B) := by
      rw [pow_add, pow_add, pow_mul']; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- GDD26 App. A.4, common-denominator transport and binary numerator/denominator lengths. -/
theorem retained_word (a : Input) (ell : ℚ) (he : ell ∈ scaleGrid a.B a.valid.1)
    (g : Gamma a.n) (hg : GammaAt a ell g) (B : RationalBasis a.n) (hl : SameLattice B g.basis)
    (pass : (Superlattice.exactColumnRadius B : ℚ) ≤ fmax a.n ell)
    (i j : Fin a.n) (z : ℤ) (hz : z ∈ wordsQ (B i j)) : bits z ≤ payloadBits a := by
  obtain ⟨D,hD,hsize,div⟩ := reachable_denominator a ell he g hg
  have den := entry_den_dvd_of_mem_lattice g.basis (hl ▸ A4Math.col_mem_lattice B j) i
  have eqn := encRat_length_le_of_abs_le_pow (B i j) D _ hD (den.trans div)
    (radius_magnitude a ell he B pass i j)
  rw [Encoding.encRat_length] at eqn
  have mesh : 2*(primeBits a + a.S + candidateEncodingBound a.B + 10*a.n)+17 ≤ meshBits a := by
    unfold meshBits
    omega
  simp only [wordsQ,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl | rfl
  · change (B i j).num.natAbs.size ≤ _
    unfold payloadBits
    omega
  · change (B i j).den.size ≤ _
    unfold payloadBits
    omega

/-- Frozen Obligations.reducedWordsBound, including every conforming choice,
the retained Γ header and all matrix words after the radius check. -/
theorem reducedWordsBound_holds : GammaWordsBound → ForReductions ReducedWordsBound := by
  rintro words r spec a ell he g ⟨before,reachable,ok⟩
  obtain ⟨B,hB,rfl,pass⟩ := reduced_return ok
  by_cases valid : ValidInput before.basis
  · have eqn : B = r.select before.basis := by
      simpa only [reduced,ite_eq_left valid,costed_value,PMF.mem_support_pure_iff,Option.some.injEq] using hB
    intro z hz
    simp only [gammaWords,wordsB,List.mem_cons,List.mem_append] at hz
    rcases hz with hp | hu | hn | matrix
    · exact words a ell he before reachable z (by simp [gammaWords,hp])
    · exact words a ell he before reachable z (by simp [gammaWords,hu])
    · exact words a ell he before reachable z (by simp [gammaWords,wordsB,hn])
    · obtain ⟨row,hr,ent⟩ := List.mem_flatten.mp matrix
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨entry,hj,hw⟩ := List.mem_flatten.mp ent
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
      exact retained_word a ell he before reachable B (eqn ▸ (spec _ valid).1) pass i j z hw
  · simp [reduced,valid,costed_value] at hB

end LinftySVP.Layered.Main.C5
