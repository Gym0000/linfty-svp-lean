import LinftySVP.Layered.Impl.ReduceBasis.Kern4Window
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFuelV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26
open SlideGramSize (Common)
open MV.Exact
open private C5.completion_unit_all C5.install_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private C5.matrix_entries_width from LinftySVP.Layered.Proofs.C5.Cost
open private MV.Exact.tail_power MV.Exact.returned_power from LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitFuelV6
open private MV.Exact.linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- The two internal LLL matrices are bounded by the original width even
when the tail has zero columns. No exponential space factor enters the word bound. -/
theorem reserveVisitEncoding {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    max (width (visitInstallTail B j)+2) (width (visitLifted B j)+2) ≤ (m+d+2)^122*(width B+2) := by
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
  have ac := fullColRank_mul_intMatrix D dom.independent _ (C5.completion_unit_all z)
  have ht : r-1≤x := (Nat.sub_le ..).trans hr
  apply MV.Exact.linearize (x := x) (k := 121) hx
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
  have tail := MV.Exact.tail_power hx A ac dom.positive hm hr ca caW
  change width (visitInstallTail B j) ≤ x^(e+114) at tail
  have xw : width (intMatrixRat X) ≤ x^(e+105) := MV.Exact.returned_power hx V (C5.install_unit_all D z) hr vc
  have yc := (Common.input P).mul (Common.input (intMatrixRat X))
  have yw : width (visitLifted B j) ≤ x^(e+118) := by
    apply (C5.matrix_entries_width hr _ hm yc.entry).trans
    calc
      _ ≤ 2*x+1+2*(2*x+1)+x*x*(6*(x^(e+19)+x^(e+105)+x)+3) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  exact max_le ((Nat.add_le_add_right tail 2).trans (by c5_matrix_bound hx))
    ((Nat.add_le_add_right yw 2).trans (by c5_matrix_bound hx))

private theorem visitKernelWords {m d r s u : ℕ} (hr : r ≤ d) (sw : u+2 ≤ (m+d+2)^122*(s+2)) :
    kernelWords m r u ≤ reserveWords m d s := by
  let x := m+d+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have coeff : 8388608 ≤ x^23 := Nat.pow_le_pow_left hx 23
  calc
    _ ≤ (x^23*x^8)*(x^122*(s+2)) := Nat.mul_le_mul
      (Nat.mul_le_mul coeff (Nat.pow_le_pow_left (show m+r+2 ≤ x by dsimp [x]; omega) 8)) sw
    _ = x^153*(s+2) := by rw [←Nat.mul_assoc,←pow_add,←pow_add]
    _ ≤ x^304*(s+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

/-- Both actual nested conditioner LLL calls fit the parent reservation.
The returned bank rule retains the same protected registers and cost. -/
theorem reserveVisitLLL (w : Window) {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257 < p) (fit : (reserveStar.budget p B).fits w) {j : ℕ} (hj : j < d) :
    let q := visitNode p B (j+1)
    Kern3.BankArrayRule w (SlideInstall.bufferStart (q+96) m (d-j)) (visitInstallTail B j) ∧
      Kern3.BankArrayRule w q (visitLifted B j) := by
  intro q
  let tail := SlideInstall.bufferStart (q+96) m (d-j)
  have high : 257 < q := by
    have start := (visitLayouts_ok B (p+2*m*d) (j+1) (by omega)).cursor
    change p+2*m*d+96+2*(d*d) ≤ q at start
    omega
  have th : 257 < tail := by dsimp only [tail,SlideInstall.bufferStart]; omega
  obtain ⟨tailRank,liftedRank⟩ := visit_lll_ranks B ad hj
  obtain ⟨tailCap,liftedCap⟩ := max_le_iff.mp (reserveVisitEncoding B ad hj)
  obtain ⟨tailTop,liftedTop⟩ := reserve_visit_required p B ad hp hj
  rw [reserve_budget] at fit
  obtain ⟨top,word⟩ := fit
  have funds : reserveWords m d (width B) ≤ (w.env 0).width :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans word)
  exact ⟨Kern3.conditionBank_of_array _ th (lllRegsP_linear w _ tail th tailRank
      ((le_max_left ..).trans (tailTop.trans top)) ((visitKernelWords (by omega) tailCap).trans funds)),
    Kern3.conditionBank_of_array _ high (lllRegsP_linear w _ q high liftedRank
      ((le_max_left ..).trans (liftedTop.trans top)) ((visitKernelWords (by omega) liftedCap).trans funds))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
