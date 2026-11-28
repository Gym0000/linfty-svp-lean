import LinftySVP.Layered.Impl.ReduceBasis.KernDual
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueryWidths
import LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 FasterSVP.GDD26.A4Math C5.Widths
open private C5.input_columns C5.reduced_columns C5.install_gs C5.columnBound_mono C5.matrix_entries_width
  C5.lll_same_gs C5.tidy_from_gs from LinftySVP.Layered.Proofs.C5.Cost
open private C5.install_out C5.tidy_out C5.change_combine C5.primal_unit_all C5.return_unit_all
  from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.position_zero from LinftySVP.Layered.Proofs.C5.Voronoi

theorem widthsOfPower {a : Input} {m d e X} (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^e) (degree : 2*e+54 ≤ 1536)
    (fit : stdWidth a ≤ X) : DualWidths B (SlideSizeBounds.dataWidth B) X := by
  have k := (kernel_of_power B rank hm hd wb degree 0).operands
  exact widthsOfData B rank ⟨k.one,k.le.trans fit,k.bin.trans fit,k.dot.trans fit,k.rnd.trans fit⟩

/-- The transform actually returned by the selected primal call on a reverse dual. -/
theorem primalChangePower {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B) (pos : 0<d)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    width (intMatrixRat (C5.primal (@exactMV) B).out) ≤ x^(e+60) := by
  let z := (exactMV B).out
  let U := (C5.install B z).out
  have shortest := mv_exact d B pos le_rfl rank
  have mag := C5.input_columns B _ le_rfl
  have nz : z≠0 := fun eq => shortest.2.1 (show position B z=0 from eq ▸ C5.position_zero B)
  have head := isShortest_norm_le_radius shortest (col_mem_lattice B ⟨0,pos⟩) (rank.ne_zero _) (mag _)
  have gs := C5.install_gs B rank pos _ mag z nz head
  have red : SizeReduced (applyChange B U) := by
    dsimp only [U]
    rw [C5.install_out,C5.tidy_out,C5.change_combine]
    exact reduceSuffix_sizeReduced _ 0 (by intros; omega)
  have cols := C5.reduced_columns _ red _ gs
  have bound : 2*width B+d+d+1 ≤ x^(e+12) := by c5_matrix_bound hx
  have p := (change_power hx B rank U hm hd wb (C5.columnBound_mono cols bound)).2
  rw [show max e (e+12)+48=e+60 by omega] at p
  exact p

theorem returnChangePower {d x e} (hx : 2 ≤ x) (U : Change d) (unit : IsUnit U.det) (hd : d ≤ x)
    (wu : width (intMatrixRat U) ≤ x^e) : width (intMatrixRat (returnDual U)) ≤ x^(e+40) := by
  have un := C5.ArithmeticProof.cast_unit U unit
  have eq : dual (intMatrixRat U)=(intMatrixRat U)⁻¹.transpose := by
    rw [dual_formula (intMatrixRat U) (Matrix.linearIndependent_cols_of_det_ne_zero un.ne_zero),Matrix.mul_inv_rev,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ un,Matrix.one_mul,← Matrix.transpose_nonsing_inv]
  let b := SlideGramSize.inverseWidth d (width (intMatrixRat U))
  have entries (i j : Fin d) : (encRat (intMatrixRat (returnDual U) i j)).length ≤ 6*b+3 := by
    let y := (intMatrixRat U)⁻¹ j.rev i.rev
    have h : (encRat y).length ≤ 6*b+3 := (SlideGramSize.Common.input (intMatrixRat U)).inv.entry j.rev i.rev
    change (encRat ((returnDual U i j : ℤ) : ℚ)).length ≤ _
    simp only [returnDual,tabulate_eq,eq,Matrix.transpose_apply]
    change (encRat ((y.num : ℤ) : ℚ)).length ≤ _
    simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at h ⊢
    change 2*(y.num.natAbs.size+1)+3 ≤ _
    have := y.den_pos
    have den : 1 ≤ y.den.size := by
      by_contra! hn
      have z := Nat.size_le.mp (show y.den.size≤0 by omega)
      simp at z
    omega
  apply (C5.matrix_entries_width hd _ hd entries).trans
  dsimp only [b,SlideGramSize.inverseWidth]
  c5_matrix_bound hx

/-- Column bounds for the two changes measured at the end of tidy use the original
basis of the same lattice, even if the LLL input is a much larger presentation. -/
theorem tidyChangePowers {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B) (V : Change d)
    (unit : IsUnit V.det) (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) :
    let C := applyChange B V
    let Z := combine V (lll C).out
    let A := applyChange B Z
    width A ≤ x^(e+60) ∧ width (intMatrixRat Z) ≤ x^(e+60) ∧
      width (intMatrixRat (LLL.updated A Z)) ≤ x^(e+60) := by
  intro C Z A
  have eq : A=applyChange C (lll C).out := C5.change_combine B V _
  have gs := C5.lll_same_gs B rank V unit _ (C5.input_columns B _ le_rfl)
  have red := (lll_stops C (fullColRank_mul_intMatrix B rank V unit)).2
  have cols := C5.reduced_columns A (eq ▸ red) _ (eq ▸ gs)
  have afterCols := C5.tidy_from_gs B Z _ (eq ▸ gs)
  have bound : 2*width B+d+d+1 ≤ x^(e+12) := by c5_matrix_bound hx
  have before := change_power hx B rank Z hm hd wb (C5.columnBound_mono cols bound)
  have after := (change_power hx B rank (C5.tidy B Z).out hm hd wb (C5.columnBound_mono afterCols bound)).2
  rw [C5.tidy_out] at after
  rw [show max e (e+12)+48=e+60 by omega] at before after
  exact ⟨before.1,before.2,after⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
