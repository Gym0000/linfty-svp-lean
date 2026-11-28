import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveVisitWords
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveKernels
import LinftySVP.Layered.Impl.ReduceBasis.Kern3InstallEndpoint

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26
open SlideGramSize
open private C5.completion_unit_all C5.install_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private C5.ArithmeticProof.cast_unit C5.ArithmeticProof.block_projection C5.ArithmeticProof.leading
  C5.ArithmeticProof.intervalCols from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.matrix_entries_width from LinftySVP.Layered.Proofs.C5.Cost
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

def visitInstallTail {m d} (B : Mat m d) (j : ℕ) :=
  let D := visitDual B j
  C5.block (applyChange D (C5.completion (childRun D).out)) 1 (d-j-1)

def visitLifted {m d} (B : Mat m d) (j : ℕ) :=
  let D := visitDual B j
  let P := C5.block (applyChange B (conditionPrefix B j).out) 0 (d-j)
  applyChange P (returnDual (C5.install D (childRun D).out).out)

theorem visit_lll_ranks {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    FullColRank (visitInstallTail B j) ∧ FullColRank (visitLifted B j) := by
  let D := visitDual B j
  have tail := fullColRank_mul_intMatrix D ((visit_admissible B ad hj).independent) _ (C5.completion_unit_all (childRun D).out)
  have P := block_rank _ (fullColRank_mul_intMatrix B ad.independent _ (prefix_unit B j)) 0 (d-j) (by omega)
  exact ⟨block_rank _ tail 1 (d-j-1) (by omega),
    fullColRank_mul_intMatrix _ P _ (C5.return_unit_all _ (C5.install_unit_all D (childRun D).out))⟩

/-- Project off just the first column. The only inverse in this projection is
a one by one Gram matrix, including when the remaining block is empty. -/
private theorem tail_power {m r x k} (hx : 2≤x) (A : Mat m r) (rank : FullColRank A) (pos : 0<r)
    (hm : m≤x) (hr : r≤x) {t : ℕ} (c : Common A t) (ht : t ≤ x^k) :
    width (C5.block A 1 (r-1)) ≤ x^(k+28) := by
  let F := C5.ArithmeticProof.leading A 1 (by omega)
  let J := C5.ArithmeticProof.intervalCols A 1 (r-1) (by omega)
  have f : Common F t := c.select id (Fin.castLE (by omega))
  have s : Common J t := c.select id (fun z => ⟨1+z.val,by omega⟩)
  have mat := ((Common.one m).sub ((f.mul (f.transpose.mul f).inv).mul f.transpose)).mul s
  rw [C5.ArithmeticProof.block_projection A rank 1 (r-1) (by omega)]
  apply (C5.matrix_entries_width (show r-1≤x by omega) _ hm mat.entry).trans
  simp only [inverseWidth,Nat.one_mul,Nat.mul_one]
  c5_matrix_bound hx

private theorem returned_power {r x k} (hx : 2≤x) (U : Change r) (unit : IsUnit U.det) (hr : r≤x)
    (wu : width (intMatrixRat U) ≤ x^k) :
    width (intMatrixRat (returnDual U)) ≤ x^(k+22) := by
  have un := C5.ArithmeticProof.cast_unit U unit
  have dualEq : dual (intMatrixRat U)=(intMatrixRat U)⁻¹.transpose := by
    rw [dual_formula (intMatrixRat U) (Matrix.linearIndependent_cols_of_det_ne_zero un.ne_zero),
      Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ un,Matrix.one_mul,← Matrix.transpose_nonsing_inv]
  let b := inverseWidth r (width (intMatrixRat U))
  have entries (i j : Fin r) : (encRat (intMatrixRat (returnDual U) i j)).length ≤ 6*b+3 := by
    let y := (intMatrixRat U)⁻¹ j.rev i.rev
    have h : (encRat y).length ≤ 6*b+3 := (Common.input (intMatrixRat U)).inv.entry j.rev i.rev
    change (encRat ((returnDual U i j : ℤ) : ℚ)).length ≤ _
    simp only [returnDual,tabulate_eq,dualEq,Matrix.transpose_apply]
    change (encRat ((y.num : ℤ) : ℚ)).length ≤ _
    simp only [Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at h ⊢
    change 2*(y.num.natAbs.size+1)+3 ≤ _
    have den : 1≤y.den.size := by
      by_contra! hn
      have z := Nat.size_le.mp (show y.den.size≤0 by omega)
      have := y.den_pos
      simp at z
    omega
  apply (C5.matrix_entries_width hr _ hr entries).trans
  dsimp only [b,inverseWidth]
  c5_matrix_bound hx

/-- Both LLL inputs are measured against the original matrix. The absolute
fuel value is paid in cells without squaring its encoding-width parameter. -/
theorem visit_fuel_cells {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    max (4*(6*width (visitInstallTail B j)*(d-j-1)*(d-j-1)+2))
      (4*(6*width (visitLifted B j)*(d-j)*(d-j)+2)) ≤ reserveCells m d (width B) := by
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  let r := d-j
  have rd : r≤d := Nat.sub_le ..
  have hr := rd.trans hd
  let D := visitDual B j
  let P := C5.block (applyChange B (conditionPrefix B j).out) 0 r
  let z := (childRun D).out
  let V := (C5.install D z).out
  let X := returnDual V
  let A := applyChange D (C5.completion z)
  have dom := visit_admissible B ad hj
  have ht : r-1≤x := (Nat.sub_le ..).trans hr
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by positivity : 0<3^d))
  apply linearize (x := x) (k := 127) hx
  intro e wb
  have lift {v : ℕ} (h : v+2 ≤ x^16*(width B+2)) : v ≤ x^(e+19) := by
    have pad : width B+2 ≤ x^(e+3) := (Nat.add_le_add_right wb 2).trans
      (show x^e+2 ≤ x^(e+3) by c5_matrix_bound hx)
    apply ((Nat.le_add_right v 2).trans h).trans
    calc
      _ ≤ x^16*x^(e+3) := Nat.mul_le_mul_left _ pad
      _ = x^(e+19) := by rw [← pow_add]; congr 1; omega
  have wd : width D ≤ x^(e+19) := lift (reserve_dual_width B ad j)
  have wp : width P ≤ x^(e+19) := (reserve_leading_width _ rd).trans (lift (reserve_prefix_width B ad j))
  obtain ⟨zc,vc⟩ := reserve_child_powers hx D dom hm hr wd
  change zwidth z ≤ x^(e+67) at zc
  change width (intMatrixRat V) ≤ x^(e+83) at vc
  have cc := completion_power hx z dom.positive hr zc
  change width (intMatrixRat (C5.completion z)) ≤ x^(e+83) at cc
  have ca : Common A (width D+width (intMatrixRat (C5.completion z))+r) :=
    (Common.input D).mul (Common.input _)
  have caW : width D+width (intMatrixRat (C5.completion z))+r ≤ x^(e+86) := by
    exact (Nat.add_le_add (Nat.add_le_add wd cc) hr).trans (by c5_matrix_bound hx)
  have tail := tail_power hx A (fullColRank_mul_intMatrix D dom.independent _ (C5.completion_unit_all z)) dom.positive hm hr ca caW
  change width (visitInstallTail B j) ≤ x^(e+114) at tail
  have xw : width (intMatrixRat X) ≤ x^(e+105) := returned_power hx V (C5.install_unit_all D z) hr vc
  have yc := (Common.input P).mul (Common.input (intMatrixRat X))
  have yw : width (visitLifted B j) ≤ x^(e+118) := by
    apply (C5.matrix_entries_width hr _ hm yc.entry).trans
    calc
      _ ≤ 2*x+1+2*(2*x+1)+x*x*(6*(x^(e+19)+x^(e+105)+x)+3) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  change max (4*(6*width (visitInstallTail B j)*(r-1)*(r-1)+2))
    (4*(6*width (visitLifted B j)*r*r+2)) ≤ x^(e+127)
  exact max_le (by c5_matrix_bound hx) (by c5_matrix_bound hx)

theorem reserve_visit_required {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    let q := visitNode p B (j+1)
    let r := d-j
    Kern3.requiredTop (SlideInstall.bufferStart (q+96) m r) (visitInstallTail B j) ≤ reserveTop p B ∧
      Kern3.requiredTop q (visitLifted B j) ≤ reserveTop p B := by
  intro q r
  have addr := reserve_visit_kernels p B ad hp hj (q := q) (Or.inr rfl)
    (u := m) (v := r) (k := 0) (by omega) (by dsimp [r]; omega) (by omega)
  have ranked := visit_lll_ranks B ad hj
  have fuel := (visit_fuel_cells B ad hj).trans (Nat.le_add_left (reserveCells m d (width B)) p)
  exact ⟨Kern3.requiredTop_of_fuel_bound _ ranked.1
      ((Kern3.installAddress (show 0<r by dsimp [r]; omega)).trans addr.2.2) ((le_max_left ..).trans fuel),
    Kern3.requiredTop_of_fuel_bound _ ranked.2 addr.1 ((le_max_right ..).trans fuel)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
