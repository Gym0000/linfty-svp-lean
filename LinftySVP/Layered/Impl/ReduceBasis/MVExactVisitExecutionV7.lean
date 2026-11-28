import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallSourceV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitNumericalFuelV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallNativeV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallIndirectV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory FasterSVP.GDD26
open ConditionBank (code)
open private Kern4.visitKernelWords from LinftySVP.Layered.Impl.ReduceBasis.Kern4ReserveVisits

theorem visitLLLAt₂ (w : Window) {m d} (A : Mat m d) (q : ℕ) (hq : 257<q)
    (rank : FullColRank A) (room : Kern3.requiredTop q A≤w.hi)
    (wide : Kern4.kernelWords m d (width A)≤(w.env 0).width) : Kern3.BankArrayRule w q A := by
  obtain ⟨addr,fuel⟩ := max_le_iff.mp room
  have start := Kern4.startWidths₂_linear A rank addr (Kern.window_bits w) fuel
    (le_trans (by unfold Kern4.kernelWords; ring_nf; omega) wide)
  exact Kern3.conditionBank_of_array A hq (Kern4.lllRegsP_any₂ w A q hq (SlideLLL.numerical hq A rank)
    start (Kern4.visitBounds₂_linear A rank wide))

theorem visitReserveLLL₂ {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let q := visitNode p B (j+1)
    let t := SlideInstall.bufferStart (q+96) m (d-j)
    Kern3.BankArrayRule w t (visitInstallTail B j) ∧ Kern3.BankArrayRule w q (visitLifted B j) := by
  intro q t
  have room : p+2*m*d+96+2*(d*d)≤q := (visitLayouts_ok B (p+2*m*d) (j+1) (by omega)).cursor
  have tailHigh : 257<t := by dsimp only [t,SlideInstall.bufferStart]; omega
  obtain ⟨tt,lt⟩ := reserve_visit_required p B ad hp hj
  obtain ⟨te,le⟩ := max_le_iff.mp (Kern4.reserveVisitEncoding B ad hj)
  obtain ⟨tr,lr⟩ := visit_lll_ranks B ad hj
  have wx := fit.2
  change reserveWords m d (width B)+_+2≤_ at wx
  exact ⟨visitLLLAt₂ w _ t tailHigh tr (tt.trans fit.1) ((Kern4.visitKernelWords (by omega) te).trans (by omega)),
    visitLLLAt₂ w _ q (by omega) lr (lt.trans fit.1) ((Kern4.visitKernelWords (by omega) le).trans (by omega))⟩

private theorem installSourceWithFuel₂ {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    InstallWindow.Safety w SlideProgram.install (Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount)) := by
  intro l a next
  have room := (visitKernelRoom p B hp ad hj (Or.inr (rfl : l.fp=visitNode p B (j+1))) (Nat.le_add_right m d)
    ((Nat.sub_le d j).trans (Nat.le_add_left d m)) (Nat.zero_le _)).2.2
  have budget := visitInnerReserveWords B ad hj
  have wr := fit.2; change reserveWords m d (width B)+_+2≤_ at wr
  have cap : (m+(d-j)+2)*(4*visitInnerOperands a+4)≤(w.env 0).width :=
    (Nat.mul_le_mul_right _ (by omega : m+(d-j)+2≤ m+d+2)).trans ((Nat.le_add_right ..).trans (budget.trans (by omega)))
  have ledger := visitLedgerWords ad hj fit
  have bill := ledger.2.2.2.2.1; have peak := ledger.2.2.2.2.2
  change ((visitArmLedger B j).1+(C5.install a.basis a.coeff).localOps+arithmeticFee (visitSecondWidth B j)).size≤_ at bill
  change (max (max (visitArmLedger B j).2 (C5.install a.basis a.coeff).peak) (visitSecondWidth B j)).size≤_ at peak
  apply visitPlacedInstallSource w l a next.descriptor next.dataCursor next.childCount (visit_admissible B ad hj) (room.trans_le fit.1) cap
  · exact (Nat.size_le_size ((Nat.le_add_left ..).trans (Nat.le_add_right ..))).trans bill
  · exact (Nat.size_le_size ((le_max_right ..).trans (le_max_left ..))).trans peak
  · exact ((visitReserveLLL₂ p B hp ad hj w fit).1).weaken (fun _ h => h) (fun _ _ _ _ h => h) Finset.sdiff_subset le_rfl
  · exact ((visitInstallInnerKernels p B hp ad hj w fit).2).weaken (fun _ h => h) (fun _ _ _ _ h => h) Finset.sdiff_subset le_rfl

theorem visitNumericalAtReserve {R : UniformPreparedResources} (law : ReservePreparedWordLaw R)
    (ep : UniformPreparedSpec.Endpoint R) {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (shell : VisitBranchShell p B j w)
    (phases : 4≤d-j → ShortFuelPhases (basic_of_endpoint ep) (visitDual B j) (visitWork p B j+7)
      (by have := visit_work_high p B hp hj.le; omega)) (access : VisitInstallDynamicAccess w p B hp hj) :
    ∀ u, VisitInstallInput w p B j u → ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧ SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v :=
  visitNumericalOfFuelPhases law ep p B hp ad hj w fit shell phases
    (visitLentInstall_of_accesses p B hp ad hj w fit (installSourceWithFuel₂ p B hp ad hj w fit)
      (visitInstallAccess_of_dynamic w p B hp hj access))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
