import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallArrivalV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
set_option maxHeartbeats 1500000

private theorem callInput {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {u : Memory} (carried : Known (visitRetainedFields p B j) u) (answer : Known (visitAnswerFields p B j) u) :
    let l := visitInstallLayout p B hp hj
    let fp := p+2*m*d
    let next := visitLayouts B fp (j+1)
    let led := visitArmLedger B j
    Known (visitInvokeArgs fp led.1 led.2 next.descriptor next.dataCursor next.childCount l
      (visitDual B j) (childRun (visitDual B j)).out) u := by
  intro l fp next led
  have src := (known_append _ _ u).mpr ⟨carried,answer⟩
  apply known_of_subset _ src
  intro x hx
  simp only [visitInvokeArgs,visitInvokeCaller,visitWireInputs,visitRetainedFields,visitCarryFields,visitAnswerFields,
    initialControls,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,visitInstallLayout,fp,l,next,led,visitNode] at hx ⊢
  clear carried answer src
  tauto

private theorem visitRestored {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d) {u v : Memory}
    (entry : Known (visitRetainedFields p B j++visitAnswerFields p B j) u)
    (fr : SameOutside (visitInvokeArea (p+2*m*d) (visitInstallLayout p B hp hj)) u v)
    (out :
      let fp := p+2*m*d
      let next := visitLayouts B fp (j+1)
      let led := visitArmLedger B j
      let I := visitInstalled B j
      Known (change (visitPlanesAt p B j).install I.out::
        visitInvokeResumed fp led.1 led.2 I.localOps I.peak next.descriptor next.dataCursor next.childCount) v) :
    Known (visitTailArgs p B j++visitCarryFields p B j) v := by
  let fp := p+2*m*d
  let a := visitPlanesAt p B j
  let q := visitNode p B (j+1)
  let r := d-j
  have origin : p+2*(m*d)=fp := by dsimp only [fp]; ring
  have base := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d)≤visitNode p B j at base
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉,o₁₀⟩ := (visitTailPlaneOrder p B j)
  have write := Journal.record (j := Journal.entry (visitRetainedFields p B j++visitAnswerFields p B j))
    (fun _ h => known_of_mem entry h) fr out
  apply Journal.read write
  simp only [visitInvokeResumed,visitTailArgs,visitCarryFields,visitRetainedFields,visitAnswerFields,visitInstallLedger,
    addLedger,VisitLayout.cursor,initialControls,List.cons_append,List.nil_append,visitNode]
  slide_read_sources
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
  all_goals change _∉({14,151,152,155} ∪ Finset.Ico q (q+87)) ∪
    (Face.bankArea ∪ Finset.Ico q (q+80) ∪ Finset.Ico (q+96) _ ∪ Finset.Ico a.install (a.install+2*(r*r))) ∪
    (Face.bankArea ∪ Finset.Ico (fp+12) (fp+17))
  all_goals simp [Face.bankArea] <;> dsimp only [fp,a,r,q] at * <;> omega

theorem visitInstallTransaction_of_lent {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (arrival : VisitCallerArrival w p B j) (body : VisitLentInstall w p B hp hj) : VisitInstallTransaction w p B j := by
  let fp := p+2*m*d
  let l := visitInstallLayout p B hp hj
  let next := visitLayouts B fp (j+1)
  let led := visitArmLedger B j
  let D := visitDual B j
  let z := (childRun D).out
  let I := visitInstalled B j
  let a := visitPlanesAt p B j
  have first := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at first
  have ord : TailPlaneOrder a (visitNode p B j) m d (d-j) l.fp := visitTailPlaneOrder p B j
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈,o₉,o₁₀⟩ := ord
  have cap := visitKernelRoom p B hp ad hj (Or.inr (rfl : l.fp=visitNode p B (j+1))) (Nat.le_add_right m d)
    (show d-j≤ m+d by omega) (Nat.zero_le _)
  have top : reserveTop p B ≤ w.hi := fit.1
  have beginAt : l.fp+96 ≤ l.work := by dsimp [SlidePlacedInstall.Layout.work,SlidePlacedInstall.Layout.base,SlideInstall.bufferStart]; omega
  have qq := numericalRoom l.work m (d-j)
  have lllTop : LLL.limit l.work m (d-j) ≤ SlideInstall.ceiling l.work m (d-j) := le_max_left ..
  have pool : SlideInstall.ceiling l.work m (d-j) < reserveTop p B := cap.2.2
  have dims := visitTailRoom p B hp ad hj w fit
  have wc := visitDirectoryRoom p B (j+1)
  change next.descriptor ≤ l.fp ∧ next.dataCursor ≤ l.fp ∧ next.childCount ≤ l.fp at wc
  have dl : l.dst=a.install := rfl
  have counters := visitLedgerWords ad hj fit
  have bw : (led.1+I.localOps).size ≤ (w.env 0).width := (Nat.size_le_size (Nat.le_add_right
    (led.1+I.localOps) (arithmeticFee (visitSecondWidth B j)))).trans counters.2.2.2.2.1
  have pw : (max led.2 I.peak).size ≤ (w.env 0).width := (Nat.size_le_size (le_max_left
    (max led.2 I.peak) (visitSecondWidth B j))).trans counters.2.2.2.2.2
  have run := visitInvokeWithBody w l D z fp led.1 led.2 next.descriptor next.dataCursor next.childCount (by (dsimp only [fp]; omega)) (by omega)
    (by omega) (by omega) dims.2.2.2.1 (by have hi := dims.2.2.2.2.1; omega) (by omega) (by omega) (by omega) bw pw body
  intro u input
  obtain ⟨answer,records⟩ := visitCommittedAnswer p B hp hj input
  have full := arrival u input
  obtain ⟨v,k,st,pay,fr,out⟩ := run u (callInput p B hp hj full answer)
  have known := (known_append ..).mp (visitRestored p B hp hj ((known_append ..).mpr ⟨full,answer⟩) fr out)
  have bill := visitPlacedInstallFee p B hp ad hj
  refine ⟨v,k,st,pay.trans (by simpa only [Nat.add_assoc] using bill),fr.mono ?_,known.1,known.2,(visitInvokeHistory p B hp hj input fr)⟩
  intro i hit
  change i∈({14,151,152,155} ∪ Finset.Ico l.fp (l.fp+87)) ∪
    (Face.bankArea ∪ Finset.Ico l.fp (l.fp+80) ∪ Finset.Ico (l.fp+96) (SlideInstall.ceiling l.work m (d-j)) ∪
      Finset.Ico l.dst (l.dst+2*((d-j)*(d-j)))) ∪ (Face.bankArea ∪ Finset.Ico (fp+12) (fp+17)) at hit
  change i∈Face.bankArea ∪ Finset.Ico fp (reserveTop p B)
  simp only [Face.bankArea,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hit ⊢
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
