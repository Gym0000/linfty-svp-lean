import LinftySVP.Layered.Proofs.C5.WidthsExplicitProjection

/-! Recover integer coordinates with the rational left inverse of the
actual input block. The geometric bound on the selected vector applies to
both code paths and its denominator is inherited from the block. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 FasterSVP.GDD26.A4Math Preprocessing
open Impl.ReduceBasis SlideGramSize
open private lambda_le_member from LinftySVP.Layered.Proofs.C5.Slide
open private leftCoordinates coordinates_left input_columns coord_le_norm col_entry_abs ColumnBound
  from LinftySVP.Layered.Proofs.C5.Cost

theorem coordinates_common {m d x k} (hx : 2 ≤ x) (B : Mat m d)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) : Common (leftCoordinates B) (x^(k+24)) := by
  have b := Common.input B
  apply ((b.transpose.mul b).inv.mul b.transpose).mono
  unfold inverseWidth
  c5_matrix_bound hx

theorem lattice_common {m d r} (B : Mat m d) (Y : Mat m r) {b : ℕ}
    (mem : ∀ j, col Y j ∈ FasterSVP.GDD26.lattice B) (mag : ∀ i j, |(Y i j : ℝ)| ≤ (2:ℝ)^b) :
    Common Y (width B+b) := by
  have den := Encoding.denLcm_size_le B
  refine ⟨denLcm B,denLcm_pos B,by unfold width; omega,
    fun i j => entry_den_dvd_of_mem_lattice B (mem j) i,?_⟩
  intro i j
  exact (mag i j).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The radius is measured before taking coordinates. In particular no
complexity or size estimate for either oracle is needed for its answer. -/
theorem selected_radius {m d} (B : Mat m d) (hd : 0 < d) (rank : FullColRank B) :
    FasterSVP.GDD26.norm (position B (selectCoeff B).out) ≤ (2:ℝ)^(d+1+2*width B) := by
  have bound := (selected_bound B hd rank).2
  have lam := (lambda_le_member B (col_mem_lattice B ⟨0,hd⟩) (rank.ne_zero _)).trans
    (input_columns B _ le_rfl _)
  have dim : (d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast (Nat.lt_two_pow_self : d<2^d).le
  have twice : 2*(d:ℝ) ≤ (2:ℝ)^(d+1) := by rw [pow_succ]; linarith
  rw [pow_add (2:ℝ) (d+1)]
  exact bound.trans (mul_le_mul twice lam (lambda1_nonneg _) (by positivity))

theorem select_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (pos : 0 < d) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^k) :
    zwidth (selectCoeff B).out ≤ x^(k+40) := by
  let z := (selectCoeff B).out
  let Y : Mat m 1 := fun r _ => position B z r
  have y := lattice_common B Y (fun _ => ⟨z,rfl⟩)
    (fun i _ => (coord_le_norm (position B z) i).trans (selected_radius B pos rank))
  have mat := (coordinates_common hx B hm hd wb).mul y
  have eq : (leftCoordinates B).mulVec (position B z) = fun j => (z j : ℚ) := by
    unfold position
    rw [Matrix.mulVec_mulVec,coordinates_left B rank,Matrix.one_mulVec]
  have each (i : Fin d) : (z i).natAbs.size+1 ≤ x^(k+36) := by
    have entry := mat.entry i 0
    have read : (leftCoordinates B * Y) i 0 = (z i : ℚ) := congrFun eq i
    rw [read,Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at entry
    apply (show (z i).natAbs.size+1 ≤ 6*(x^(k+24)+(width B+(d+1+2*width B))+m)+3 by omega).trans
    c5_matrix_bound hx
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  apply (Nat.add_le_add_left sum 1).trans
  c5_matrix_bound hx

theorem selected_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let M := Top.projectedBlock (rounds A j.val).out j
    zwidth (selectCoeff M).out ≤ stdWidth a :=
  std (select_power (two a) _ (projected_rank h j) (by omega) (dimension a)
    ((Nat.sub_le ..).trans (dimension a)) (projected_power h j)) (by decide)

theorem exact_coeff_width_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n)
    (small : a.n-j.val < 64) :
    zwidth (exactMV (Top.projectedBlock (rounds A j.val).out j)).out ≤ stdWidth a := by
  simpa only [selectCoeff,ite_eq_left small,query] using selected_width_std h j

end LinftySVP.Layered.Main.C5.Widths
