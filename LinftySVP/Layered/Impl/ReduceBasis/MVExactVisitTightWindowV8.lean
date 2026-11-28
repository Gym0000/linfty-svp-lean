import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitExecutionV7
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishTidy
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitPrefixTransferV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory FasterSVP.GDD26
open private Kern4.visitKernelWords from LinftySVP.Layered.Impl.ReduceBasis.Kern4ReserveVisits

def visitDataWindow {m d} (p : ℕ) (B : Mat m d) : Window :=
  let t := reserveTop p B
  ⟨258,t,reserveWords m d (width B)-(addressBits t+2),by decide⟩

theorem visitDataWindow_width {m d} (p : ℕ) (B : Mat m d) :
    ((visitDataWindow p B).env 0).width=max (reserveWords m d (width B)) (addressBits (reserveTop p B)+2) := by
  simp [visitDataWindow,Window.env]; omega

theorem visitDataWindow_slack {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (w : Window)
    (fit : (reserveStar.budget p B).fits w) :
    ((visitDataWindow p B).env 0).width+4 ≤ (w.env 0).width := by
  rw [visitDataWindow_width]
  have ab : 9 ≤ addressBits (reserveTop p B) := (Nat.size_le_size (by (unfold reserveTop; omega)) : (258:ℕ).size ≤ _)
  have wd := fit.2
  change reserveWords m d (width B)+addressBits (reserveTop p B)+2 ≤ _ at wd
  have room : 4 ≤ reserveWords m d (width B) := by
    unfold reserveWords
    change 2*2 ≤ (m+d+2)^304 * (width B+2)
    exact Nat.mul_le_mul ((by decide : 2 ≤ 2^304).trans (Nat.pow_le_pow_left (by omega : 2 ≤ m+d+2) 304)) (Nat.le_add_left 2 (width B))
  omega

theorem visitTightNative {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j} (hj : j < d) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    InstallWindow.Safety (visitDataWindow p B) SlideProgram.install
      (Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount)) := by
  intro l a next
  let w := visitDataWindow p B
  let U := SlideInstall.finalChange a
  have words : reserveWords m d (width B) ≤ (w.env 0).width := by rw [visitDataWindow_width]; exact le_max_left .. 
  have dom : SlideOracleV2.Admissible a.basis := visit_admissible B ad hj
  have room := (visitKernelRoom p B hp ad hj (Or.inr (rfl : l.fp=visitNode p B (j+1))) (Nat.le_add_right m d)
    ((Nat.sub_le d j).trans (Nat.le_add_left d m)) (Nat.zero_le _)).2.2
  have budget := (visitInnerReserveWords B ad hj).trans words
  have cap := (Nat.mul_le_mul_right (4*visitInnerOperands a+4) (by omega : m+(d-j)+2 ≤ m+d+2)).trans
    ((Nat.le_add_right ..).trans budget)
  have lim : LLL.limit l.work m (d-j) ≤ w.hi := (le_max_left ..).trans room.le
  have hi := l.high
  have hwork : 257 < l.work := by
    dsimp only [SlidePlacedInstall.Layout.work,SlidePlacedInstall.Layout.base,SlideInstall.bufferStart]; omega
  have dimensions := numericalRoom l.work m (d-j)
  have mh : m ≤ w.hi := by
    have pos : 0 < d-j := by omega
    have md := Nat.le_mul_of_pos_right m pos
    omega
  have inner := visitLLLAt₂ w _ l.work hwork (visit_lll_ranks B ad hj).1 (reserve_visit_required p B ad hp hj).1
    ((Kern4.visitKernelWords (by omega) (max_le_iff.mp (Kern4.reserveVisitEncoding B ad hj)).1).trans words)
  have unit : IsUnit U.det := InstallWindow.tidy_unit a dom.positive
  have tidy := Kern4.tidyRegsP₂ w a.basis U l.work hwork dom.independent unit dom.positive lim mh
    (Kern4.tidyWidths₂_linear _ _ (fullColRank_mul_intMatrix a.basis dom.independent U unit) ((Nat.le_add_left ..).trans budget))
  have counters := reserve_prefix_counters B ad (j+1) (by omega)
  have eq := visitLedgerFinal B hj
  have co := congrArg Prod.fst eq
  have pk := congrArg Prod.snd eq
  dsimp only [visitReductionLedger,visitSecondLedger,visitInstallLedger,addLedger] at co pk
  have bill : (visitInstalled B j).localOps ≤ (conditionPrefix B (j+1)).localOps := by omega
  have peak : (visitInstalled B j).peak ≤ (conditionPrefix B (j+1)).peak := by omega
  exact visitPlacedInstallSource w l a _ _ _ dom room cap
    ((Nat.size_le_size bill).trans (counters.2.1.trans words)) ((Nat.size_le_size peak).trans (counters.2.2.trans words))
    (inner.weaken (fun _ h => h) (fun _ _ _ _ h => h) Finset.sdiff_subset le_rfl) tidy

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
