import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDebitV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitMetersV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open private C5.matRead from LinftySVP.Layered.Proofs.C5.Slide

def visitLastChange {m d} (B : Mat m d) (j : ℕ) : Change d :=
  let U := (conditionPrefix B j).out
  let r := d-j
  let P := C5.block (applyChange B U) 0 r
  let D := visitDual B j
  let X := returnDual (C5.install D (childRun D).out).out
  combine U (embed 0 (combine X (lll (applyChange P X)).out))

/-- Exact model debits and final change on the selected branch of this visit. -/
theorem visit_model_debits {m d} (B : Mat m d) (j : ℕ) :
    let U := (conditionPrefix B j).out
    let r := d-j
    let P := C5.block (applyChange B U) 0 r
    let D := visitDual B j
    let Z := childRun D
    let I := C5.install D Z.out
    let X := returnDual I.out
    let Y := applyChange P X
    let T := C5.tidy B (visitLastChange B j)
    (conditionAt B U r).out=T.out ∧
      (conditionAt B U r).work = arithmeticFee (firstWidth B U r) + Z.work + I.work +
        arithmeticFee (secondWidth Y I.out X) + (lll Y).work + T.work := by
  dsimp only
  by_cases small : d-j<4
  all_goals
    simp only [conditionAt,C5.matRead,visitLastChange,visitDual,childRun,firstWidth,secondWidth,
      small,↓reduceIte,work_bind,show ∀ n, (C5.arithmetic n ()).work=arithmeticFee n by
        intro n; simp [C5.arithmetic,Run.work],Nat.add_assoc]
    exact ⟨rfl,trivial⟩

theorem visit_record_debit {m d} (D : Mat m d) (ad : SlideOracleV2.Admissible D) :
    64+63*(childRun D).calls.length ≤ 2*(width D+2)^8 := by
  have cap : (childRun D).calls.length ≤ 3*(6*width D*d+2)+1 := by
    by_cases small : d<4
    · simp [childRun,small,C5.query]
    have cnt := (SlidePort.shape (@basicMV) (Mapped.shortArgs D) .shortVia).count
    rw [(ConditionProgram.half_slots D).1] at cnt
    change (shortVia (@basicMV) D (half d)).calls.length ≤ _ at cnt
    simpa only [childRun,small,ite_false] using cnt.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (short_rounds_bound D ad)) 1)
  have dim : d ≤ width D := by unfold C5.width; omega
  have pos : 1 ≤ width D := by unfold C5.width; omega
  have prod := Nat.mul_le_mul_left (6*width D) dim
  calc
    _ ≤ 64+63*(3*(6*width D*width D+2)+1) := by gcongr <;> omega
    _ ≤ _ := by obtain ⟨w,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : width D ≠ 0)
                rw [e]; ring_nf; omega

/-- The fixed per-visit cap reserves the flattened descriptor occurrences,
the loop administration, and the final exactInputs bill. -/
def visitAllowance {m d} (B : Mat m d) (j : ℕ) :=
  (conditionAt B (conditionPrefix B j).out (d-j)).work -
    (64+63*(childRun (visitDual B j)).calls.length+lastInputDebit B j)

theorem visitAllowance_debit {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) :
    visitCharge B j (visitAllowance B j) = (conditionAt B (conditionPrefix B j).out (d-j)).work := by
  let U := (conditionPrefix B j).out
  let D := visitDual B j
  have recs := visit_record_debit D (visit_admissible B ad hj)
  have words : width D ≤ firstWidth B U (d-j) := by dsimp only [D,visitDual,U,firstWidth]; omega
  have cap := Nat.pow_le_pow_left (Nat.add_le_add_right words 2) 8
  have head : 64+63*(childRun D).calls.length ≤ arithmeticFee (firstWidth B U (d-j)) := by
    unfold arithmeticFee; omega
  obtain ⟨out,cost⟩ := visit_model_debits B j
  have tail : lastInputDebit B j ≤ (C5.tidy B (visitLastChange B j)).work := by
    by_cases last : j+1=d
    · have finalOut : (conditioner B).out=(C5.tidy B (visitLastChange B j)).out := by
        have splitRun := prefix_succ B j hj
        rw [last] at splitRun
        exact (congrArg Run.out splitRun).trans out
      rw [lastInputDebit,ite_eq_left last,finalOut]
      have paid := last_tidy_balance B (visitLastChange B j) ad
      omega
    · simp [lastInputDebit,last]
  change 64+63*(childRun (visitDual B j)).calls.length ≤ arithmeticFee (firstWidth B (conditionPrefix B j).out (d-j)) at head
  unfold visitCharge visitAllowance
  omega

theorem visitAllowance_total {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) :
    visitFeeTotal B (visitAllowance B) := by
  have paid := Finset.sum_congr (s₁ := Finset.range d) rfl
    (fun j h => visitAllowance_debit B ad (Finset.mem_range.mp h))
  simp only [visitCharge,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,smul_eq_mul,
    ← Finset.mul_sum,sum_last_input B ad.positive] at paid
  have calls := prefix_calls_sum B d le_rfl
  have work := prefix_work_sum B d le_rfl
  change (conditioner B).calls.length=_ at calls
  change (conditioner B).work=_ at work
  unfold visitFeeTotal
  rw [fullFrontCharge_eq]
  rw [Nat.mul_comm d 64] at paid
  have openFee := opening_from_query_fee B
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
