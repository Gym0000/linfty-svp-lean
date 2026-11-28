import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageMath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.prefixAnswer_bound C5.input_columns C5.coord_le_norm C5.leftCoordinates C5.coordinates_left
  C5.install_gs C5.columnBound_mono C5.reduced_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.lambda_le_member C5.install_out C5.tidy_out C5.change_combine C5.block_zero C5.leading
  from LinftySVP.Layered.Proofs.C5.Slide

theorem reserve_leading_width {m d} (B : Mat m d) {r : ℕ} (hr : r ≤ d) :
    width (C5.block B 0 r) ≤ width B := by
  rw [C5.block_zero B hr]
  have s := size_column_block_le B (Fin.castLE hr) (fun i j h => Fin.ext (congrArg (fun t : Fin d => t.val) h)) hr
  change size (C5.leading B r hr) ≤ size B at s
  unfold C5.width
  omega

private theorem answer_radius {m r} (D : Mat m r) (ad : SlideOracleV2.Admissible D) :
    (childRun D).out ≠ 0 ∧ FasterSVP.GDD26.norm (position D (childRun D).out) ≤
      (2:ℝ)^(5+r*3+2*width D) := by
  obtain ⟨nz,limit⟩ := C5.prefixAnswer_bound D ad.positive ad.independent
  have first := (C5.lambda_le_member D (col_mem_lattice D ⟨0,ad.positive⟩) (ad.independent.ne_zero _)).trans
    (C5.input_columns D _ le_rfl _)
  have dim : (r:ℝ)+1 ≤ (2:ℝ)^r := by exact_mod_cast (Nat.lt_two_pow_self : r<2^r)
  refine ⟨nz,limit.trans ?_⟩
  calc
    32*((r:ℝ)+1)^3*lambda1 D ≤ (2:ℝ)^5*((2:ℝ)^r)^3*2^(2*width D) := by
      rw [show (2:ℝ)^5=32 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) dim 3) (by norm_num))
        first (lambda1_nonneg _) (by positivity)
    _ = _ := by rw [pow_add (2:ℝ) (5+r*3),pow_add (2:ℝ) 5 (r*3),pow_mul (2:ℝ) r 3]

/-- Widths of the actual answer of either conditioner branch and the
unimodular change returned by its following install. -/
theorem reserve_child_powers {m r x e} (hx : 2≤x) (D : Mat m r) (ad : SlideOracleV2.Admissible D)
    (hm : m≤x) (hr : r≤x) (wd : width D ≤ x^e) :
    zwidth (childRun D).out ≤ x^(e+48) ∧
    width (intMatrixRat (C5.install D (childRun D).out).out) ≤ x^(e+64) := by
  let z := (childRun D).out
  let b := 5+r*3+2*width D
  let Y : Mat m 1 := fun i _ => position D z i
  obtain ⟨nz,rad⟩ := answer_radius D ad
  have y := lattice_common D Y (fun _ => ⟨z,rfl⟩)
    (fun i _ => (C5.coord_le_norm (position D z) i).trans rad)
  have recover : (C5.leftCoordinates D).mulVec (position D z) = fun i => (z i : ℚ) := by
    unfold position
    rw [Matrix.mulVec_mulVec,C5.coordinates_left D ad.independent,Matrix.one_mulVec]
  have each (i : Fin r) : (z i).natAbs.size+1 ≤ x^(e+40) := by
    have w := ((coordinates_common hx D hm hr wd).mul y).entry i 0
    have read : (C5.leftCoordinates D * Y) i 0=(z i : ℚ) := congrFun recover i
    rw [read,Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at w
    apply (show (z i).natAbs.size+1 ≤ 6*(x^(e+24)+(width D+(5+r*3+2*width D))+m)+3 by omega).trans
    c5_matrix_bound hx
  constructor
  · have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
    apply (Nat.add_le_add_left sum 1).trans
    c5_matrix_bound hx
  · let U := (C5.install D z).out
    have gs := C5.install_gs D ad.independent ad.positive b
      (C5.columnBound_mono (C5.input_columns D _ le_rfl) (by dsimp only [b]; omega)) z nz rad
    have reduced : SizeReduced (applyChange D U) := by
      dsimp only [U]
      rw [C5.install_out,C5.tidy_out,C5.change_combine]
      exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
    have h : b+r+r+1 ≤ x^(e+16) := by dsimp only [b]; c5_matrix_bound hx
    have out := (change_power hx D ad.independent U hm hr wd
      (C5.columnBound_mono (C5.reduced_columns _ reduced _ gs) h)).2
    rwa [show max e (e+16)+48=e+64 by omega] at out

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
