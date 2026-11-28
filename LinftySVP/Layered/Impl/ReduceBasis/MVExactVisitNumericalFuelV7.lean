import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitSelectedArrivalV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelConsumer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxRecDepth 18000

private theorem readLargeReturn (w : Window) {m r} (D : Mat m r) (fp cur old pk : ℕ) (saved : Fin 7 → ℤ)
    (hf : 257<fp) (lo : fp+96≤cur) (valid : saved 0=(fp:ℤ))
    (receive : ExecutesIn w (code ConditionProgram.receiveChild) (largeReturnInput D fp cur old pk saved)) :
    Top.PFrag w (code ConditionProgram.receiveChild) (receiveHeadWrites ∪ restoreWrites ∪ receiveWrites fp)
      (largeReturnInput D fp cur old pk saved) (longResult D fp cur old pk saved) 66 := by
  let child := cur+7
  let s := shortVia (@basicMV) D (half r)
  let dst := SlidePort.outputBase child m r
  let dir := SlidePort.descBase child m r
  let endAt := SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia
  obtain ⟨b,run⟩ := receive_uniform fp cur old pk s.localOps s.peak dst s.calls.length dir endAt saved hf (by omega) valid
  intro u h
  obtain ⟨v,k,st⟩ := receive u h
  obtain ⟨z,j,other,fee,fr,out⟩ := run b.window b.fits_window u ⟨h.1.1,h.2.1,h.2.2⟩
  obtain rfl : v=z := uniqueMemory st other
  have bound : child≤dst := by dsimp [dst,SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase]; omega
  have same (i : ℕ) (high : child≤ i) : v i=u i := by
    apply fr
    simp [receiveHeadWrites,restoreWrites,receiveWrites,show ctl=256 from rfl]; dsimp only [child] at high; omega
  exact ⟨v,k,st,(unique_steps st other).le.trans fee,fr,out.1,out.2,
    fun i => (same _ (by omega : child≤dst+i.val)).trans (h.1.2.1 i),
    DurableDir.keep h.1.2.2 (fun i low _ => same i low)⟩

/-- Use both externally supplied shell ends on the same physical call. The
short kernel's fuel window comes from the third-round phase interface. -/
private theorem fromLargeShell {R : UniformPreparedResources} (ep : UniformPreparedSpec.Endpoint R)
    {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) (large : 4≤d-j) :
    let fp := p+2*m*d
    let D := visitDual B j
    let cur := visitWork p B j
    let high := show 257<cur+7 by have := visit_work_high p B hp hj.le; dsimp only [cur]; omega
    let src := (visitPlanesAt p B j).dual
    let old := visitOldOps B j
    let pk := visitOldPeak B j
    let saved := visitSaved fp
    ShortFuelPhases (basic_of_endpoint ep) D (cur+7) high →
    LargeVisitShell w D fp cur src old pk saved →
    ∀ g, Known (longArgs D fp cur src old pk saved) g →
      ∃ v k, Steps w (code (ConditionProgram.longCall Mapped.basicCode)) g v k ∧
        SameOutside (longBranchArea D fp cur) g v ∧ longResult D fp cur old pk saved v := by
  intro fp D cur high src old pk saved phases shell g entry
  let child := cur+7
  have hf : 257<fp := by dsimp [fp]; omega
  have base := visit_frame_room p B hp ad hj
  change fp+96≤visitNode p B j ∧ visitNode p B j+3≤cur ∧ _ at base
  have lo : fp+96≤cur := base.1.trans ((Nat.le_add_right ..).trans base.2.1)
  obtain ⟨x,k,prep,_,prepareFrame,mid⟩ := Kern2.paidP (long_opening D fp cur src old pk saved hf lo
    (visit_buffer p B hp hj) (visit_admissible B ad hj)) shell.prepare g entry
  obtain ⟨y,i,call,_,callFrame,output⟩ := short_saved_at_reserve_of_fuel_phases ep B ad p hp hj large w fit phases x mid.1
  have holds : largeReturnInput D fp cur old pk saved y := by
    refine ⟨output,?_,transport ?_ callFrame mid.2.2⟩
    · intro a
      have := a.isLt
      change y (cur+a.val)=_
      exact (callFrame _ (by change cur+a.val∉Face.bankArea ∪ Finset.Ico (cur+7) _; simp [Face.bankArea]; omega)).trans (mid.2.1 a)
    · simp only [parentReturnFields,safe_cons,safe_nil,and_true,field,park_scalar]
      change _ ∧ _ ∧ _ ∧ _
      simp [Face.bankArea,cur,fp] at * <;> omega
  obtain ⟨v,t,back,_,last,ret⟩ := readLargeReturn w D fp cur old pk saved hf lo (by simp [saved,visitSaved]) shell.receive y holds
  have sub₂ : Face.bankArea ∪ Finset.Ico child (shortBudget child D).top ⊆ longBranchArea D fp cur :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have sub₃ : receiveHeadWrites ∪ restoreWrites ∪ receiveWrites fp ⊆ longBranchArea D fp cur :=
    Finset.subset_union_right.trans Finset.subset_union_right
  refine ⟨v,k+(i+(t+0)),Grid.Link.steps ?_ (prep.seq (call.seq (back.seq (Steps.skip w v)))),
    (prepareFrame.mono (Finset.subset_union_left)).trans ((callFrame.mono sub₂).trans (last.mono sub₃)),ret⟩
  change Grid.Link.Equiv (.seq (.seq _ _) (.seq _ (.seq _ .skip))) (seqs [_,_,_,_])
  intro pc
  simp only [seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc]
  rfl

theorem visitSelectedFromShell {R : UniformPreparedResources} (law : ReservePreparedWordLaw R)
    (ep : UniformPreparedSpec.Endpoint R) {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (shell : VisitBranchShell p B j w)
    (phases : 4≤d-j → ShortFuelPhases (basic_of_endpoint ep) (visitDual B j) (visitWork p B j+7)
      (by have := visit_work_high p B hp hj.le; omega)) : VisitSelectedReturn w p B j := by
  intro g gate
  have high := (glueRegistersGuard p B hp ad fit).1
  have room := visit_frame_room p B hp ad hj
  have top : reserveTop p B≤w.hi := fit.1
  have small3 : 3<w.hi := by change 256<w.hi at high; omega
  have test : bits (g (150 : Fin 256).val)≤(w.env 0).width := gate.test ▸ Top.bitsDiff (by omega) small3
  have args := gate.args
  by_cases sm : d-j<4
  · simp only [VisitBranchShell,sm,ite_true] at shell
    simp only [visitArmInput,sm,ite_true] at args
    obtain ⟨z,k,st,_,fr,out⟩ := small_arm_in_reserve R law ep p B hp ad hj w fit (basic_of_endpoint ep) _ _ _
      (visit_buffer p B hp hj) shell g args
    refine ⟨_,_,Steps.ifFalse (r := (150 : Fin 256)) (gate.test ▸ by omega) high test st,z,?_,?_,SameOutside.update_singleton z ctl 1⟩
    · simpa only [visitArmReturn,sm,ite_true] using out
    · simpa only [visitArmArea,sm,ite_true] using fr
  · simp only [VisitBranchShell,sm,ite_false] at shell
    simp only [visitArmInput,sm,ite_false] at args
    obtain ⟨z,k,st,fr,out⟩ := fromLargeShell ep p B hp ad hj w fit (by omega) (phases (by omega)) shell g args
    refine ⟨z,_,Steps.ifTrue (r := (150 : Fin 256)) (gate.test ▸ by omega) high test st,z,?_,?_,SameOutside.refl _ _⟩
    · simpa only [visitArmReturn,sm,ite_false] using out
    · simpa only [visitArmArea,sm,ite_false] using fr

/-- The numerical field for the new short-fuel route. The selected arm's
shell and phases are provider arguments; the remaining numerical body is the
borrowed nested install at the committed cursor. -/
theorem visitNumericalOfFuelPhases {R : UniformPreparedResources} (law : ReservePreparedWordLaw R)
    (ep : UniformPreparedSpec.Endpoint R) {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (shell : VisitBranchShell p B j w)
    (phases : 4 ≤ d-j → ShortFuelPhases (basic_of_endpoint ep) (visitDual B j) (visitWork p B j+7)
      (by have := visit_work_high p B hp hj.le; omega)) (body : VisitLentInstall w p B hp hj) :
    ∀ u, VisitInstallInput w p B j u → ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧ SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v :=
  visitNumerical_of_selected_and_lent p B hp ad hj w fit (visitSelectedFromShell law ep p B hp ad hj w fit shell phases) body

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
