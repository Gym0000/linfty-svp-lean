import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitAllowanceV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCounters
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitLedgerV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 C5.Widths SlideSteps FasterSVP.GDD26
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords
open private preparedCoeffPower from LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands

/-- Prefix, first fee and the selected child are charged to the next occurrence. -/
theorem shell_visit_work {m d} (B : Mat m d) {j : ℕ} (hj : j<d) :
    (conditionPrefix B j).work + arithmeticFee (firstWidth B (conditionPrefix B j).out (d-j)) +
      (childRun (visitDual B j)).work ≤ (exactMV B).work := by
  have cap := reserve_prefix_work B (j+1) (by omega)
  rw [prefix_succ B j hj,work_bind] at cap
  rw [((visit_model_debits B j).2)] at cap
  omega

/-- The actual transformed basis, integer change and selected vector of the basic child. -/
theorem shell_basic_words {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    let D := visitDual B j
    Mapped.widthArg D (lll D).out+(d-j)+2 ≤ reserveWords m d (width B) := by
  intro D
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x]; omega
  have hr : d-j≤x := by dsimp [x]; omega
  have rank := visit_admissible B ad hj
  let C := applyChange D (lll D).out
  apply linearize (x := x) (k := 303) hx
  intro e wb
  have base : width B+2 ≤ x^(e+3) := 
    (Nat.add_le_add_right wb 2).trans (by c5_matrix_bound hx)
  have dual : width D ≤ x^(e+19) := calc
    _ ≤ x^16*x^(e+3) := ((Nat.le_add_right _ 2).trans (reserve_dual_width B ad j)).trans (Nat.mul_le_mul_left _ base)
    _ = _ := by rw [←pow_add]; congr 1; omega
  obtain ⟨cw,uw⟩ := lll_output_power hx D rank.independent hm hr dual
  have zw := preparedCoeffPower hx C (fullColRank_mul_intMatrix D rank.independent _ (lll_unit D)) rank.positive hm hr cw
  change width D+width C+width (intMatrixRat (lll D).out)+zwidth (svpPrepared C).out+(d-j)+2 ≤ _
  calc
    _ ≤ x^(e+19)+x^(e+19+58)+x^(e+19+58)+x^(e+19+58+40)+x+2 := by gcongr
    _ ≤ _ := by c5_matrix_bound hx

theorem shell_arm_ledger_words {m d p j} {B : Mat m d} {w : Window}
    (ad : SlideOracleV2.Admissible B) (hj : j<d) (fit : (reserveStar.budget p B).fits w)
    {s : Run (Coeff (d-j))} (arm : childRun (visitDual B j)=s) :
    (visitOldOps B j+s.localOps).size≤(w.env 0).width ∧
      (max (visitOldPeak B j) s.peak).size≤(w.env 0).width := by
  subst s
  obtain ⟨_,_,_,_,units,peaks⟩ := visitLedgerWords ad hj fit
  exact ⟨(Nat.size_le_size ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans units,
    (Nat.size_le_size ((le_max_left ..).trans (le_max_left ..))).trans peaks⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
