import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallBoundsV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

def visitAnswerFields {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let ptr := visitAnswerPtr p B j
  let l := visitArmLedger B j
  [reg 14 fp,field fp 11 (visitNode p B (j+1)),field fp 21 ptr,field fp 12 l.1,field fp 13 l.2,
    coeff ptr (childRun (visitDual B j)).out]

private theorem answerAtArm {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {u : Memory} (arm : visitArmReturn p B j u) :
    let c := visitRecord p B j
    Known (visitAnswerFields p B j) u ∧ DurableDir (visitWork p B j) c.stop c.directory c.queries u := by
  intro c
  let fp := p+2*m*d
  let cur := visitWork p B j
  let D := visitDual B j
  let n := visitNode p B j
  let r := d-j
  have hnode := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d)≤n at hnode
  have step : n+3≤cur := visit_work_fresh p B j
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  by_cases small : d-j<4
  · simp only [visitArmReturn,small,ite_true] at arm
    change smallVisitResult D fp cur old pk u at arm
    let t := C5.query (@basicMV) D
    have stop : visitNode p B (j+1)=askWork cur m r := by
      change (if d-j<4 then _ else _)=_; exact ite_eq_left small
    have ref := small_chunk_return D (cur-3) cur small (by omega) (by omega) arm.2
    have data : DurableDir cur c.stop c.directory c.queries u := by
      change DurableDir (cur-3+3) _ _ _ u at ref
      rw [Nat.sub_add_cancel (by omega : 3≤cur)] at ref
      exact ref
    refine ⟨?_,data⟩
    simp only [visitAnswerFields,visitAnswerPtr,visitArmLedger,childRun,small,ite_true,addLedger,stop]
    have words := arm.1
    change Known (initialControls fp ++ [field fp 12 (old+t.localOps),field fp 13 (max pk t.peak),
      field fp 14 (cur+5),field fp 15 (askWork cur m r),field fp 16 1,field fp 21 (cur+5),
      field fp 75 1,field fp 76 cur,field fp 11 (askWork cur m r),coeff (cur+5) t.out]) u at words
    obtain ⟨regs,ops,peak,_,_,_,ptr,_,_,cursor,z,_⟩ := (known_append ..).mp words
    exact ⟨regs.1,cursor,ptr,ops,peak,z,trivial⟩
  · simp only [visitArmReturn,small,ite_false] at arm
    change longResult D fp cur old pk (visitSaved fp) u at arm
    let child := cur+7
    let args := Mapped.shortArgs D
    let t := C5.shortVia (@basicMV) D (half r)
    let stop := SlidePort.scratchBase child args .shortVia
    have endAt : visitNode p B (j+1)=stop := by
      change (if d-j<4 then _ else _)=_; exact if_neg small
    have report := arm.2.1
    change Known (receivedParent fp old pk t.localOps t.peak (SlidePort.outputBase child m r) t.calls.length
      (SlidePort.descBase child m r) stop) u at report
    obtain ⟨ptr,_,ops,peak,_,cursor,_⟩ := report
    simp only [visitAnswerFields,visitAnswerPtr,visitArmLedger,childRun,small,ite_false,addLedger,endAt]
    refine ⟨⟨(scalar_holds ..).mpr ((arm.1 0).trans rfl),cursor,ptr,ops,peak,(arm.2.2.1),trivial⟩,?_⟩
    change DurableDir cur (if d-j<4 then _ else stop) (if d-j<4 then _ else SlidePort.descBase child m r) (childRun D).calls u
    simp only [small,ite_false,childRun]
    intro v eq
    exact (arm.2.2.2) v (fun i lo hi => eq i (by change cur+7≤ i at lo; omega) hi)

theorem visitCommittedAnswer {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {w : Window} {v : Memory} (entry : VisitInstallInput w p B j v) :
    let c := visitRecord p B j
    Known (visitAnswerFields p B j) v ∧ DurableDir (visitWork p B j) c.stop c.directory c.queries v := by
  intro c
  let fp := p+2*m*d
  let node := visitNode p B j
  let cur := visitWork p B j
  have hi := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d)≤node at hi
  have gap : node+3≤cur := visit_work_fresh p B j
  have before := (visitAnswerRoom p B j).1
  change cur≤visitAnswerPtr p B j at before
  obtain ⟨y,exit,closed⟩ := entry.2.1
  obtain ⟨_,z,_,ret,_,jump⟩ := exit
  obtain ⟨s,directory⟩ := answerAtArm p B hp hj ret
  have fr : SameOutside ({ctl} ∪ closeWrites fp node) z v :=
    (jump.mono Finset.subset_union_left).trans (closed.mono Finset.subset_union_right)
  refine ⟨transport ?_ fr s,DurableDir.keep directory ?_⟩
  · dsimp only [visitAnswerFields]
    simp only [safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply parkCoeff; intro i lo up)
    all_goals simp [closeWrites,show ctl=256 from rfl] <;> dsimp only [fp] at * <;> omega
  · intro i lo up
    change cur≤ i at lo
    exact fr i (by simp [closeWrites,show ctl=256 from rfl]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
