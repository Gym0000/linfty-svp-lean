import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRoomV7
import LinftySVP.Layered.Impl.ReduceBasis.Kern4ReserveVisits
open scoped BigOperators
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26
open private C5.install_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

def visitInstalled {m d} (B : Mat m d) (j : ℕ) := C5.install (visitDual B j) (childRun (visitDual B j)).out
def visitReturned {m d} (B : Mat m d) (j : ℕ) := returnDual (visitInstalled B j).out
def visitProjectedBasis {m d} (B : Mat m d) (j : ℕ) := C5.block (applyChange B (conditionPrefix B j).out) 0 (d-j)
def visitCombined {m d} (B : Mat m d) (j : ℕ) := combine (visitReturned B j) (lll (visitLifted B j)).out

theorem visitTidyOutput {m d} (B : Mat m d) {j : ℕ} (hj : j<d) :
    (conditionPrefix B (j+1)).out=(C5.tidy B (visitLastChange B j)).out := by
  rw [prefix_succ B j hj]
  exact (visit_model_debits B j).1

theorem visitTailPassWords {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d) :
    let r := d-j
    Kern4.passWords r r (width (intMatrixRat (visitInstalled B j).out))+
      Kern4.passWords m d (SlideTidy.costArg B (visitLastChange B j)) ≤ reserveWords m d (width B) := by
  intro r
  let x := m+d+2
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let P := visitProjectedBasis B j
  let D := visitDual B j
  let V := (visitInstalled B j).out
  let X := visitReturned B j
  let Z := visitCombined B j
  let E := embed (d := d) 0 Z
  let A := visitLastChange B j
  let F := applyChange B A
  let last := (conditionPrefix B (j+1)).out
  have finalEq : LLL.updated F A=last := by
    have done := visitTidyOutput B hj
    rw [SlideTidy.model] at done
    exact done.symm
  have hx : 2≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  have rd : r≤d := Nat.sub_le ..
  have hr := rd.trans hd
  have pr : FullColRank P := C5.block_rank C (fullColRank_mul_intMatrix B ad.independent U (prefix_unit B j)) 0 r (by omega)
  apply linearize (x := x) (k := 303) hx
  intro e wb
  have wP : width P≤x^(e+60) := (reserve_leading_width C rd).trans (prefix_power hx B ad.independent hm hd wb j).2.1
  have wU : width (intMatrixRat U)≤x^(e+60) := (prefix_power hx B ad.independent hm hd wb j).2.2
  have wLast : width (intMatrixRat last)≤x^(e+60) := (prefix_power hx B ad.independent hm hd wb (j+1)).2.2
  have dw : width D≤x^(e+19) := by
    have h := reserve_dual_width B ad j
    apply (Nat.le_add_right (width D) 2).trans (h.trans _)
    calc
      x^16*(width B+2) ≤ x^16*x^(e+3) := Nat.mul_le_mul_left _ ((Nat.add_le_add_right wb 2).trans (show x^e+2 ≤ x^(e+3) by c5_matrix_bound hx))
      _ = _ := by rw [←pow_add]; congr 1; omega
  have wV : width (intMatrixRat V)≤x^(e+83) :=
    (reserve_child_powers hx D (visit_admissible B ad hj) hm hr dw).2
  have wZ : width (intMatrixRat Z)≤x^(e+120) := (KernDual.tidyChangePowers hx P pr X (C5.return_unit_all V (C5.install_unit_all _ _)) hm hr wP).2.1
  have wA : width (intMatrixRat A)≤x^(e+162) := by
    have eq : intMatrixRat A=intMatrixRat U*intMatrixRat E := by
      change intMatrixRat (combine U E)=_
      simp only [combine,intMatrixRat,Matrix.map_mul]
    rw [eq]
    simpa only [Nat.max_eq_right (show e+60 ≤ e+138 by omega)] using product_power hx _ _ hd hd hd wU (embed_power hx 0 Z hd wZ)
  have wF : width F≤x^(e+186) := by
    change width (B*intMatrixRat A)≤_
    simpa only [Nat.max_eq_right (show e≤e+162 by omega)] using product_power hx _ _ hm hd hd wb wA
  have cost : SlideTidy.costArg B A≤x^(e+191) := by
    change width B+width F+width (intMatrixRat A)+width (intMatrixRat (LLL.updated F A))≤_
    rw [finalEq]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add wb wF) wA) wLast).trans (by c5_matrix_bound hx)
  have dims : r+r+2≤x := by dsimp only [x]; have := ad.columns_le_rows; omega
  have coef : 20485≤x^15 := (show 20485≤2^15 by decide).trans (Nat.pow_le_pow_left hx 15)
  change 20485*(r+r+2)^3*(width (intMatrixRat V)+2)+20485*x^3*(SlideTidy.costArg B A+2) ≤ x^(e+303)
  calc
    _ ≤ x^15*x^3*(x^(e+83)+2)+x^15*x^3*(x^(e+191)+2) := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
