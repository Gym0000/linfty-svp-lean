import LinftySVP.Layered.Impl.ReduceBasis.MVExactFinalShort
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRouteV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

/-- The installed numerical suffix at the committed cursor of this occurrence. -/
abbrev VisitNumericalIn {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (w : Window) : Prop :=
  let q := visitNode p B (j+1)
  let t := SlideInstall.bufferStart (q+96) m (d-j)
  Kern3.requiredTop t (visitInstallTail B j) ≤ w.hi →
  Kern3.requiredTop q (visitLifted B j) ≤ w.hi →
  (d-j=1 → Kern3.BankArrayRule w t (visitInstallTail B j)) →
  ∀ u, VisitInstallInput w p B j u →
    ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧
      SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v

/-- Both branches execute under the caller's fit, with the child result and its frame
kept through the physical branch instruction. -/
theorem visit_arm_in₂ {R} (ep : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    (short : FinalShortPhases ep) {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p)
    (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j < d) (w : Window)
    (fit : (reserveStar.budget p B).fits w) (shell : VisitBranchShell p B j w) :
    Top.PFrag w armText (visitArea p B) (VisitGate p B j) (visitArmExit p B j) (visitArmFee B j) := by
  have room := visit_frame_room p B hp ad hj
  have space : reserveTop p B ≤ w.hi := fit.1
  obtain ⟨smallArea, largeArea⟩ := visit_arm_areas p B hp ad hj
  have regs : ctl < w.hi := by change 256 < w.hi; omega
  have three : 3 < w.hi := by change 256 < w.hi at regs; omega
  intro u gate
  have wd : bits (u (150 : Fin 256).val) ≤ (w.env 0).width := gate.test ▸ Top.bitsDiff (by omega) three
  have args := gate.args
  by_cases small : d-j < 4
  · simp only [VisitBranchShell, small, ite_true] at shell
    simp only [visitArmInput, small, ite_true] at args
    obtain ⟨z, k, st, bill, frame, out⟩ := small_arm_in_reserve R law ep p B hp ad hj w fit
      (basic_of_endpoint ep) _ _ _ (visit_buffer p B hp hj) shell u args
    have reset := SameOutside.update_singleton z ctl (1 : ℤ)
    refine ⟨_, _, Steps.ifFalse (r := (150 : Fin 256)) (gate.test ▸ by omega) regs wd st, ?_,
      (frame.mono smallArea).trans (reset.mono (Finset.singleton_subset_iff.mpr ((visit_control_areas p B hp ad hj).2.2))),
      u, z, gate, ?_, ?_, reset⟩
    · simp only [visitArmFee, small, ite_true]; omega
    · simpa only [visitArmReturn, small, ite_true] using out
    · simpa only [visitArmArea, small, ite_true] using frame
  · simp only [VisitBranchShell, small, ite_false] at shell
    simp only [visitArmInput, small, ite_false] at args
    obtain ⟨z, k, st, bill, frame, out⟩ := large_arm_in_reserve₂ ep short p B hp ad hj
      (Nat.le_of_not_gt small) w fit _ _ _ _ (by simp [visitSaved]) (visit_buffer p B hp hj) shell u args
    exact ⟨z, _, Steps.ifTrue (r := (150 : Fin 256)) (gate.test ▸ by omega) regs wd st,
      by simpa only [visitArmFee, small, ite_false] using Nat.add_le_add_left bill 1,
      frame.mono largeArea, u, z, gate, by simpa only [visitArmReturn, small, ite_false] using out,
      by simpa only [visitArmArea, small, ite_false] using frame, SameOutside.refl _ _⟩

/-- All six segments of one visit use the same entry memory, parent window and fee. -/
theorem visit_run_of_window_pieces₂ {R} (ep : UniformPreparedSpec.Endpoint R)
    (law : ReservePreparedWordLaw R) (short : FinalShortPhases ep)
    {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j < d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (parts : VisitWindowPieces w p B j) :
    Top.PFrag w visitText (visitArea p B)
      (iterationInput p B d j) (iterationInput p B d (j+1)) (visitAllowance B j) := by
  intro u pre
  obtain ⟨a, _, proj, pay₁, fr₁, projected⟩ := visit_projection_in p B hp ad hj w parts.projection u pre
  obtain ⟨b, _, route, pay₂, fr₂, gate⟩ := parts.route a projected
  obtain ⟨y, _, arm, pay₃, fr₃, child⟩ := visit_arm_in₂ ep law short p B hp ad hj w fit parts.branch b gate
  obtain ⟨z, _, commit, pay₄, fr₄, history⟩ := visit_commit_in p B hp ad hj w fit y (visit_arm_report p B hp hj child)
  have input : VisitInstallInput w p B j z :=
    ⟨history, ⟨y, child, fr₄⟩, u, _, pre, proj.seq (route.seq (arm.seq commit))⟩
  obtain ⟨install, lifted⟩ := reserve_visit_required p B ad hp hj
  obtain ⟨t, _, num, pay₅, fr₅, ready⟩ := parts.numerical (install.trans fit.1) (lifted.trans fit.1)
    (fun one => install_zero_lll_in_reserve p B hp ad hj one w fit) z input
  obtain ⟨v, _, dec, pay₆, fr₆, next⟩ := visit_finish_in p B hp ad hj w fit t ready
  have suffix := SlideLink.steps (visitNumericalParts.map code) _ (num.seq dec)
  have routed := SlideLink.steps (routeParts.map code) _ (route.seq (arm.seq (commit.seq suffix)))
  refine ⟨v, _, SlideLink.steps (projectionParts.map code) _ (proj.seq routed), ?_,
    fr₁.trans (fr₂.trans (fr₃.trans ((fr₄.mono (visit_control_areas p B hp ad hj).1).trans (fr₅.trans fr₆)))), next⟩
  dsimp only [bookedVisitFee] at pay₅
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
