import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellPrepare
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellCommit
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellControls
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellLarge
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellReceive
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinalVisits

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

/-- The selected caller shell in every window fitting this occurrence's original reservation. -/
theorem visitBranchShell {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    (j : ℕ) (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    VisitBranchShell p B j w := by
  let cur := visitWork p B j
  let r := d-j
  let D := visitDual B j
  by_cases small : d-j<4
  · simp only [VisitBranchShell,small,ite_true]
    refine ⟨shell_small_prepare p B hp ad hj w fit,shell_basic_at_visit p B hp ad hj small w fit,?_,
      shell_small_commit p B hp ad hj small w fit⟩
    let q := askWork cur m r
    let frame := Mapped.frame q m r
    let up := LLL.uBase (BasicPreparation.scratch q m r) m r
    let t := Mapped.preparedBase frame r
    have curHi := visit_work_high p B hp hj.le
    have room := Mapped.basicRoom q m r (by (dsimp only [q,cur,askWork]; omega))
    have high := room.uHigh.trans_le ((Nat.le_add_right ..).trans room.changeEnd)
    change KeepsControls Pick.prepared (PreparedInput D (lll D) frame up 0 0)
    exact fun pre st => shell_prepared_controls (applyChange D (lll D).out) t
      ((high.trans_le (Nat.le_add_right ..)).trans_le (Nat.le_add_right ..)) pre.2 st
  · simp only [VisitBranchShell,small,ite_false]
    exact ⟨shell_large_prepare p B hp ad hj (by omega) w fit,shell_large_receive p B hp ad hj (by omega) w fit⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
