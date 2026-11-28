import LinftySVP.Layered.Proofs.BoxPeriodization.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! # Coordinate change between the torus and the normalized basis cell -/

noncomputable section

namespace LinftySVP.Layered.Proofs.BoxPeriodization

open MeasureTheory Analysis
variable {n : ℕ}

/-- The column matrix as an equivalence from coefficient to physical coordinates. -/
def basisChange (B : RationalBasis n) (hB : B.det ≠ 0) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin n)) (realBasis B)
    (isUnit_iff_ne_zero.mpr (by rw [det_realBasis]; exact_mod_cast hB))

theorem basisChange_apply (B : RationalBasis n) (hB : B.det ≠ 0) (x : Fin n → ℝ) :
    basisChange B hB x = (realBasis B).mulVec x := by
  change Matrix.toLin (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n)) _ x = _
  rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply]

theorem basisChange_volume (B : RationalBasis n) (hB : B.det ≠ 0) :
    Measure.map (basisChange B hB) volume = (ENNReal.ofReal (covolume B))⁻¹ • volume := by
  have he : ⇑(basisChange B hB) = ⇑(Matrix.toLin' (realBasis B)) := by
    funext x
    exact (basisChange_apply B hB x).trans (Matrix.toLin'_apply _ _).symm
  rw [he, Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [det_realBasis]; exact_mod_cast hB)]
  simp [covolume, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr (by exact_mod_cast hB) : 0 < |(B.det : ℝ)|)]

/-- Product of the probability Haar measures used by the multivariate Fourier basis. -/
abbrev torusHaar (n : ℕ) : Measure (UnitAddTorus (Fin n)) :=
  Measure.pi (fun _ : Fin n => (AddCircle.haarAddCircle : Measure UnitAddCircle))

def cellRepresentative (u : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ) u).val

def physicalRepresentative (B : RationalBasis n) (hB : B.det ≠ 0) (u : UnitAddTorus (Fin n)) :
    Fin n → ℝ := basisChange B hB (cellRepresentative u)

def project (B : RationalBasis n) (hB : B.det ≠ 0) (x : Fin n → ℝ) :
    UnitAddTorus (Fin n) := fun i => ((basisChange B hB).symm x i : UnitAddCircle)

theorem measurable_representative (B : RationalBasis n) (hB : B.det ≠ 0) :
    Measurable (physicalRepresentative B hB) :=
  (basisChange B hB).toContinuousLinearEquiv.continuous.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin n → ℝ)).measurable)

theorem continuous_project (B : RationalBasis n) (hB : B.det ≠ 0) : Continuous (project B hB) :=
  continuous_pi fun i => continuous_quotient_mk'.comp
    ((continuous_apply i).comp (basisChange B hB).symm.toContinuousLinearEquiv.continuous)

theorem project_representative (B : RationalBasis n) (hB : B.det ≠ 0) (u : UnitAddTorus (Fin n)) :
    project B hB (physicalRepresentative B hB u) = u := by
  funext i
  simp only [project, physicalRepresentative, LinearEquiv.symm_apply_apply]
  exact AddCircle.coe_equivIoc

theorem project_add_lattice (B : RationalBasis n) (hB : B.det ≠ 0) (w : realLattice B)
    (y : Fin n → ℝ) : project B hB (w.val + y) = project B hB y := by
  obtain ⟨q, ⟨z, rfl⟩, h⟩ := (mem_realLattice_iff B w.val).mp w.2
  have hw : basisChange B hB (fun i => (z i : ℝ)) = w.val :=
    (basisChange_apply B hB _).trans ((realEmbedding_latticeMap B z).symm.trans h)
  funext i
  have hz : ((z i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨z i, by simp⟩
  simp only [project, ← hw, map_add, LinearEquiv.symm_apply_apply, Pi.add_apply,
    AddCircle.coe_add, hz, zero_add]

/-- Disintegration of the normalized physical cell using the measurable torus
representative. The two choices of half-open faces agree up to null sets. -/
theorem torus_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : RationalBasis n) (hB : B.det ≠ 0) (f : (Fin n → ℝ) → E) :
    (∫ u, f (physicalRepresentative B hB u) ∂torusHaar n) = ∫ x, f x ∂boxFundamentalMeasure B hB := by
  let e := basisChange B hB
  let U : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1
  let V : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1
  have hae : U =ᵐ[volume] V := Measure.ae_eq_set_pi fun _ _ => Ico_ae_eq_Ioc.symm
  have hUV : e ⁻¹' boxFundamentalDomain B hB = V := by
    symm
    rw [Set.eq_preimage_iff_image_eq e.bijective]
    change e '' (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) = _
    rw [← ZSpan.fundamentalDomain_pi_basisFun, ZSpan.map_fundamentalDomain]
    rfl
  have hem : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  calc
    _ = ∫ x in U, f (physicalRepresentative B hB (fun i => (x i : UnitAddCircle))) := by
      have h := UnitAddTorus.integral_preimage (fun u => f (physicalRepresentative B hB u)) (0 : Fin n → ℝ)
      have hset : {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin n → ℝ) i) (((0 : Fin n → ℝ) i) + 1)} = U := by
        ext x
        simp [U, Set.mem_pi]
      rw [hset] at h
      exact h
    _ = ∫ x in U, f (e x) := by
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x hx => ?_
      apply congrArg (fun a => f (e a))
      funext i
      exact AddCircle.equivIoc_coe_of_mem (by simpa using (Set.mem_univ_pi.mp hx i))
    _ = ∫ x in V, f (e x) := setIntegral_congr_set hae
    _ = ∫ x in boxFundamentalDomain B hB, f x ∂Measure.map e volume := by
      rw [hem.setIntegral_map, hUV]
    _ = _ := by
      change (∫ x in boxFundamentalDomain B hB, f x ∂Measure.map (basisChange B hB) volume) = _
      rw [basisChange_volume, Measure.restrict_smul, boxFundamentalMeasure]

end LinftySVP.Layered.Proofs.BoxPeriodization
