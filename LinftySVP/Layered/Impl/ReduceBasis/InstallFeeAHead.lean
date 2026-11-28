import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4Resources

/-! The first column seen by tidy is the primitive part of the selected
coefficient vector. Its discarded common divisor is at most twice the rank,
by the selection guarantee on the same input block. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open C5 Preprocessing FasterSVP.GDD26 SlideGramSize
open private C5.lambda_le_member C5.head_combination from LinftySVP.Layered.Proofs.C5.Slide
open private C5.position_smul C5.position_zero C5.position_injective C5.vec_pos
  from LinftySVP.Layered.Proofs.C5.Voronoi
open private C5.completion_entries from LinftySVP.Layered.Proofs.C5.Cost

/-- For a selected vector the geometric approximation bounds its integer
content, independently of the coordinate system's condition number. -/
theorem selected_gcd_le_twice_rank {m d} (M : Mat m d) (ad : SlideOracleV2.Admissible M) :
    (Finset.univ.gcd (selectCoeff M).out).natAbs ≤ 2*d := by
  let z := (selectCoeff M).out
  let g := Finset.univ.gcd z
  let v := position M (primitiveCoeffs z)
  obtain ⟨nz,short⟩ := selected_bound M ad.positive ad.independent
  have pn := primitiveCoeffs_ne_zero z nz
  have vn : v ≠ 0 := fun e => pn (C5.position_injective ad.independent (e.trans (C5.position_zero M).symm))
  have gn : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have scale : position M z = (g:ℚ) • v := by
    calc position M z = position M (g • primitiveCoeffs z) := congrArg _ (gcd_smul_primitiveCoeffs z)
         _ = _ := C5.position_smul ..
  change FasterSVP.GDD26.norm (position M z) ≤ 2*d*lambda1 M at short
  rw [scale,FasterSVP.GDD26.norm_smul _ (by exact_mod_cast gn),Rat.cast_intCast] at short
  have upper := (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr (by exact_mod_cast C5.vec_pos ad.independent pn))).mp
    (short.trans (mul_le_mul_of_nonneg_left (C5.lambda_le_member M (v := v) ⟨primitiveCoeffs z,rfl⟩ vn) (by positivity)))
  have gi : g ≤ (2*d : ℕ) := by exact_mod_cast upper
  change g.natAbs ≤ 2*d
  omega

/-- The embedded tail LLL change preserves the first completion column. -/
theorem install_final_head {m d} (M : Mat m d) (z : Coeff d) (hd : 0 < d) (nz : z ≠ 0)
    (i : Fin d) : SlideInstall.finalChange (installArgs M z) i ⟨0,hd⟩ = primitiveCoeffs z i := by
  unfold SlideInstall.finalChange
  rw [C5.head_combination hd]
  · exact (completion_spec z nz hd).2 i
  · intro j
    simp [embed, Matrix.one_apply]

/-- Every coefficient fed to the Bézout fold fits the sum of two widths
already present in the tidy charge, including the discarded divisor. -/
theorem selected_magnitude_le_tidy {m d} (M : Mat m d) (ad : SlideOracleV2.Admissible M) :
    let z := (selectCoeff M).out
    let F := SlideInstall.finalChange (installArgs M z)
    ∀ i, (z i).natAbs ≤ 2^(SlideTidy.costArg M F) := by
  intro z F i
  let g := Finset.univ.gcd z
  have prod : z i = g * primitiveCoeffs z i := congrFun (gcd_smul_primitiveCoeffs z) i
  have head := install_final_head M z ad.positive (selected_bound M ad.positive ad.independent).1 i
  have word := (SlideArrayCost.widthAt (intMatrixRat F) i ⟨0,ad.positive⟩ le_rfl).1
  change ((F i ⟨0,ad.positive⟩ : ℚ).num).natAbs.size ≤ width (intMatrixRat F) at word
  rw [Rat.num_intCast,show F i ⟨0,ad.positive⟩ = _ from head] at word
  have gd : g.natAbs ≤ 2^(width M) := by
    calc g.natAbs ≤ 2*d := selected_gcd_le_twice_rank M ad
         _ ≤ 2*2^d := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
         _ = 2^(d+1) := by ring
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by (unfold C5.width; omega))
  rw [prod,Int.natAbs_mul]
  refine (Nat.mul_le_mul gd (Nat.size_le.mp word).le).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  dsimp only [SlideTidy.costArg]
  omega

/-- A common denominator and magnitude for the actual integer completion.
The exponent keeps the factor of the rank explicit for the block tariff. -/
theorem selected_completion_common {m d} (M : Mat m d) (ad : SlideOracleV2.Admissible M) :
    let z := (selectCoeff M).out
    let s := SlideTidy.costArg M (SlideInstall.finalChange (installArgs M z))
    Common (intMatrixRat (completion z)) ((s+1)*d) := by
  intro z s
  refine ⟨1,by decide,(Nat.mul_pos (by omega) ad.positive),fun i j => ?_,fun i j => ?_⟩
  · simp [intMatrixRat]
  · have h := C5.completion_entries z ad.positive (M := 2^s) Nat.one_le_two_pow
      (selected_magnitude_le_tidy M ad) i j
    have b : (completion z i j).natAbs ≤ 2^((s+1)*d) := by
      simpa only [pow_mul,pow_succ',mul_comm 2 (2^s)] using h
    change |((completion z i j : ℚ) : ℝ)| ≤ _
    simp only [Rat.cast_intCast]
    have br : (((completion z i j).natAbs : ℕ) : ℝ) ≤ (2:ℝ)^((s+1)*d) := by exact_mod_cast b
    simpa only [Nat.cast_natAbs,Int.cast_abs] using br

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
