import LinftySVP.Lattice.Shortest
import LinftySVP.Literature.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import LinftySVP.Layered.Proofs.CubeMinkowskiFlag
import LinftySVP.Layered.Proofs.CubeMinkowskiPacking

/-!
# Minkowski's cube bounds for the rational column lattice

The first theorem bounds the shortest infinity length. The second gives a full
independent family whose product of lengths is at most the covolume. The public
endpoint is `cubeMinkowski_holds : Literature.CubeMinkowski`.

For the second theorem we minimize the sum of cleared lengths, then deform the
open unit cube along the resulting length levels. The image is a measurable
lattice packing with volume equal to the product of the selected lengths.
Blichfeldt's principle bounds its volume by that of the fundamental domain.

Sources.  Mathlib (Apache-2.0):
`MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure`,
`ZSpan.isAddFundamentalDomain'`, `ZLattice.covolume_eq_measure_fundamentalDomain`,
`ZSpan.volume_real_fundamentalDomain`, `Real.volume_pi_Ico`.  Project files:
`LinftySVP/Lattice/Basic.lean`, `LinftySVP/Lattice/Shortest.lean`,
`LinftySVP/Literature/GeometryOfNumbers.lean`.
-/

noncomputable section

namespace LinftySVP

namespace Layered

namespace Proofs

open scoped BigOperators

variable {n : ℕ}

/-! ### §1  The cube as a symmetric compact convex body -/

/-! ### §2  Minkowski's first theorem for this lattice -/

/-- The (Lebesgue) volume of the fundamental domain of the real lattice is the
covolume. -/
theorem volume_fundamentalDomain_eq_covolume (B : RationalBasis n) (hB : B.det ≠ 0) :
    MeasureTheory.volume (ZSpan.fundamentalDomain (realVectorBasis B hB))
      = ENNReal.ofReal (covolume B) := by
  have hmatrix : Matrix.of (realVectorBasis B hB) = (realBasis B).transpose := by
    ext i j
    change realVectorBasis B hB i j = (B j i : ℝ)
    exact realVectorBasis_apply B hB i j
  have hreal : MeasureTheory.volume.real (ZSpan.fundamentalDomain (realVectorBasis B hB))
      = covolume B := by
    rw [ZSpan.volume_real_fundamentalDomain, hmatrix, Matrix.det_transpose, det_realBasis]
    rfl
  have hlt : MeasureTheory.volume (ZSpan.fundamentalDomain (realVectorBasis B hB)) < ⊤ := by
    exact (ZSpan.fundamentalDomain_isBounded (realVectorBasis B hB)).measure_lt_top
      (μ := MeasureTheory.volume)
  have hfin : MeasureTheory.volume (ZSpan.fundamentalDomain (realVectorBasis B hB)) ≠ ⊤ :=
    ne_of_lt hlt
  exact (MeasureTheory.ofReal_measureReal hfin).symm.trans (congrArg ENNReal.ofReal hreal)

/-! ### §3  Transfer of an independent family from the real embedding -/

/-- The rational embedding is additive on `ℚ`-linear combinations. -/
theorem realEmbedding_sum_smul (c : Fin n → ℚ) (v : Fin n → Fin n → ℚ) :
    realEmbedding (∑ j, c j • v j) = ∑ j, (c j : ℝ) • realEmbedding (v j) := by
  ext i
  simp only [realEmbedding_apply, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Rat.cast_mul,
    Rat.cast_sum, smul_eq_mul]

/-- **Minkowski's second theorem for the cube**, in the form needed here:
`n` linearly independent vectors of the real lattice whose infinity lengths
have product at most the covolume.  This is exactly the content of
`Literature.CubeMinkowski`, transferred to the real lattice; it is *not* in
Mathlib, which only proves Minkowski's first theorem. -/
def CubeMinkowskiII (B : RationalBasis n) : Prop :=
  ∃ a : Fin n → (Fin n → ℝ),
    (∀ j, a j ∈ realLattice B) ∧ LinearIndependent ℝ (fun j => a j) ∧
      (∏ j, ‖a j‖) ≤ covolume B

/-- Transfer the attained real bound on positive-dimensional nonsingular inputs. -/
theorem cubeMinkowski_of_cubeMinkowskiII_nonsingular
    (h : ∀ (n : ℕ) (B : RationalBasis n), 1 ≤ n → B.det ≠ 0 → CubeMinkowskiII B) :
    Literature.CubeMinkowski := by
  refine ⟨?_⟩
  intro n B hn hB
  obtain ⟨a, ha, hli, hprod⟩ := h n B hn hB
  have hmem : ∀ j, ∃ v ∈ lattice B, realEmbedding v = a j := by
    intro j
    obtain ⟨v, hv, heq⟩ := (mem_realLattice_iff B (a j)).mp (ha j)
    exact ⟨v, hv, heq⟩
  choose v hv heq using hmem
  refine ⟨v, hv, ?_, ?_⟩
  · rw [linearIndependent_iff_injective_fintypeLinearCombination]
    intro c₁ c₂ heqinj
    have hli' : ∀ c : Fin n → ℝ, (∑ j, c j • a j = 0) → ∀ j, c j = 0 := by
      intro c hc
      have hceq : Fintype.linearCombination ℝ (fun j => a j) c
          = Fintype.linearCombination ℝ (fun j => a j) 0 := by
        have hz2 : Fintype.linearCombination ℝ (fun j => a j) c = 0 := by
          show (∑ j, c j • a j) = 0
          exact hc
        rw [hz2, map_zero]
      have hz : c = 0 := (LinearIndependent.fintypeLinearCombination_injective hli) hceq
      intro j
      exact (congrFun hz j).trans (by simp)
    have hlc0 : (∑ j, (c₁ - c₂) j • v j) = 0 := by
      have h : Fintype.linearCombination ℚ (fun j => v j) (c₁ - c₂) = 0 := by
        rw [map_sub, heqinj, sub_self]
      exact h
    have hz : ∀ j, (c₁ - c₂) j = 0 := by
      intro j
      have hreal : (∑ j, ((c₁ - c₂) j : ℝ) • a j) = 0 := by
        have h := congrArg realEmbedding hlc0
        rw [realEmbedding_sum_smul] at h
        have h0 : realEmbedding (0 : Fin n → ℚ) = 0 := by
          apply map_zero
        rw [h0] at h
        have hconv : (∑ j, ((c₁ - c₂) j : ℝ) • a j)
            = ∑ j, ((c₁ - c₂) j : ℝ) • realEmbedding (v j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← heq j]
        rw [hconv]
        exact h
      exact_mod_cast (hli' (fun j => ((c₁ - c₂) j : ℝ)) hreal j)
    funext j
    exact sub_eq_zero.mp (hz j)
  · have hprod' : (∏ j, infNorm (v j)) = ∏ j, ‖a j‖ := by
      apply Finset.prod_congr rfl
      intro j _
      calc infNorm (v j) = ‖realEmbedding (v j)‖ := (norm_realEmbedding (v j)).symm
        _ = ‖a j‖ := by rw [heq j]
    exact hprod'.trans_le hprod

/-! ### §4  What Minkowski's first theorem gives for this lattice -/

/-! ### §5  Minkowski's second theorem for the cube -/

/-- The attained real product bound for a positive-dimensional nonsingular rational lattice. -/
theorem cubeMinkowskiII_of_det_ne_zero (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    CubeMinkowskiII B := by
  obtain ⟨b, m, hb, hm, hmpos, hmin⟩ := CubeFlag.exists_minimal_basis B hn hB
  let T := Finset.univ.sup m + 1
  let l (j : Fin n) : Fin T := ⟨m j, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))⟩
  have hd : (0 : ℝ) < B.den := by exact_mod_cast Nat.pos_of_ne_zero B.den_ne_zero
  have hs (j : Fin n) : (B.den : ℝ)⁻¹ * (l j : ℕ) = ‖b j‖ := by
    change (B.den : ℝ)⁻¹ * (m j : ℝ) = ‖b j‖
    rw [hm j, inv_mul_cancel_left₀ hd.ne']
  refine ⟨b, hb, b.linearIndependent, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (covolume_nonneg B)).mp
  rw [← volume_fundamentalDomain_eq_covolume B hB]
  exact CubeSlices.basis_product_le_fundamentalDomain_volume B hB b l (inv_pos.mpr hd) hmpos hs hmin

/-- Minkowski's second theorem for the cube in the frozen rational-vector formulation. -/
theorem cubeMinkowski_holds : Literature.CubeMinkowski :=
  cubeMinkowski_of_cubeMinkowskiII_nonsingular fun _ B => cubeMinkowskiII_of_det_ne_zero B

end Proofs

end Layered

end LinftySVP
