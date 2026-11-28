import LinftySVP.Geometry.IntervalCover
import LinftySVP.Geometry.Tent

/-! # Weighted packing in half-open unit cubes

The first result below is the finite product-cover argument in Lemma 4.4.
It is independent of Fourier analysis and lattice periodization.
-/

noncomputable section

open scoped BigOperators

namespace LinftySVP.Geometry

/-- Product interval covers bound every finite packing by the product of their
total weights. Each unit box contributes to at most one point. -/
theorem weighted_packing_of_interval_covers {ι : Type*} [Fintype ι]
    (P : Finset (ι → ℝ)) (s : ι → Finset ℝ) (w d : ι → ℝ → ℝ)
    (hP : CubeSeparated P)
    (hmem : ∀ x ∈ P, ∀ i, x i ∈ s i)
    (hw : ∀ i x, 0 ≤ w i x)
    (hd : ∀ i y, y ∈ s i → 0 ≤ d i y)
    (hcover : ∀ i x, x ∈ s i →
      w i x ≤ ∑ y ∈ s i, if y ≤ x ∧ x < y + 1 then d i y else 0) :
    ∑ x ∈ P, ∏ i, w i (x i) ≤ ∏ i, ∑ y ∈ s i, d i y := by
  classical
  let inside : (ι → ℝ) → (ι → ℝ) → Prop :=
    fun a x => ∀ i, a i ≤ x i ∧ x i < a i + 1
  have hpoint (x : ι → ℝ) (hx : x ∈ P) :
      (∏ i, w i (x i)) ≤
        ∑ a ∈ Fintype.piFinset s, if inside a x then ∏ i, d i (a i) else 0 := by
    calc
      (∏ i, w i (x i)) ≤
          ∏ i, ∑ y ∈ s i, if y ≤ x i ∧ x i < y + 1 then d i y else 0 := by
        exact Finset.prod_le_prod₀ (fun i _ => hw i (x i))
          (fun i _ => hcover i (x i) (hmem x hx i))
      _ = _ := by
        rw [Finset.prod_univ_sum]
        apply Finset.sum_congr rfl
        intro a _
        exact Fintype.prod_ite_zero
  have hbox (a : ι → ℝ) (ha : a ∈ Fintype.piFinset s) :
      (∑ x ∈ P, if inside a x then ∏ i, d i (a i) else 0) ≤ ∏ i, d i (a i) := by
    have hweight : 0 ≤ ∏ i, d i (a i) := by
      apply Finset.prod_nonneg
      intro i _
      exact hd i (a i) ((Fintype.mem_piFinset.mp ha) i)
    by_cases hex : ∃ x ∈ P, inside a x
    · obtain ⟨x, hx, hax⟩ := hex
      have hone : ∀ y ∈ P, y ≠ x → ¬ inside a y := by
        intro y hy hne hay
        exact hne (hP.eq_of_mem_unit_cube hy hx a hay hax)
      calc
        (∑ y ∈ P, if inside a y then ∏ i, d i (a i) else 0) =
            if inside a x then ∏ i, d i (a i) else 0 := by
          apply Finset.sum_eq_single x
          · intro y hy hne
            simp [hone y hy hne]
          · simp [hx]
        _ ≤ _ := by simp [hax]
    · have hnone : ∀ x ∈ P, ¬ inside a x := by simpa using hex
      calc
        (∑ x ∈ P, if inside a x then ∏ i, d i (a i) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          simp [hnone x hx]
        _ ≤ _ := hweight
  calc
    (∑ x ∈ P, ∏ i, w i (x i)) ≤
        ∑ x ∈ P, ∑ a ∈ Fintype.piFinset s,
          if inside a x then ∏ i, d i (a i) else 0 :=
      Finset.sum_le_sum hpoint
    _ = ∑ a ∈ Fintype.piFinset s, ∑ x ∈ P,
          if inside a x then ∏ i, d i (a i) else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ Fintype.piFinset s, ∏ i, d i (a i) := Finset.sum_le_sum hbox
    _ = ∏ i, ∑ y ∈ s i, d i y := (Finset.prod_univ_sum s d).symm

/-- The product-cover argument for arbitrary nonnegative coordinate weights.
The coordinate projections themselves need not be separated. -/
theorem weighted_packing {ι : Type*} [Fintype ι]
    (P : Finset (ι → ℝ)) (w : ι → ℝ → ℝ)
    (hP : CubeSeparated P) (hw : ∀ i x, 0 ≤ w i x) :
    ∑ x ∈ P, ∏ i, w i (x i) ≤
      ∏ i, separatedWeight (P.image (fun x => x i)) (w i) := by
  classical
  let s : ι → Finset ℝ := fun i => P.image (fun x => x i)
  let d : ι → ℝ → ℝ := fun i => intervalCoverWeight (s i) (w i)
  have h := weighted_packing_of_interval_covers P s w d hP
    (fun x hx i => Finset.mem_image.mpr ⟨x, hx, rfl⟩) hw
    (fun i x _ => intervalCoverWeight_nonneg (s i) (w i) x)
    (fun i x hx => intervalCoverWeight_covers (s i) (w i) hx)
  simpa only [d, sum_intervalCoverWeight, s] using h

/-- Coordinatewise separated-set bounds tensorize for a cube-separated set. -/
theorem weighted_packing_le {ι : Type*} [Fintype ι]
    (P : Finset (ι → ℝ)) (w : ι → ℝ → ℝ) (A : ι → ℝ)
    (hP : CubeSeparated P) (hw : ∀ i x, 0 ≤ w i x)
    (hA : ∀ i (S : Finset ℝ), OneSeparated S → (∑ x ∈ S, w i x) ≤ A i) :
    ∑ x ∈ P, ∏ i, w i (x i) ≤ ∏ i, A i := by
  classical
  apply (weighted_packing P w hP hw).trans
  apply Finset.prod_le_prod₀
  · intro i _
    obtain ⟨S, _, _, heq⟩ := separatedWeight_attained (P.image (fun x => x i)) (w i)
    rw [heq]
    exact Finset.sum_nonneg (fun x _ => hw i x)
  · intro i _
    obtain ⟨S, _, hS, heq⟩ := separatedWeight_attained (P.image (fun x => x i)) (w i)
    rw [heq]
    exact hA i S hS

/-- Lemma 4.4, finite form: the one dimensional optimal tent bound multiplies
over the coordinates of any unit-separated packing. -/
theorem cube_tent_sum_le {n : ℕ} (P : Finset (Fin n → ℝ)) {r : ℝ}
    (hr : 0 ≤ r) (hP : CubeSeparated P) :
    ∑ x ∈ P, ∏ i, tent r (x i) ≤ tentMass r ^ n := by
  simpa using weighted_packing_le P (fun _ => tent r) (fun _ => tentMass r) hP
    (fun _ x => tent_nonneg r x) (fun _ S hS => tent_sum_le S hr hS)

end LinftySVP.Geometry
