import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCallerProjectionV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy

section
set_option maxHeartbeats 1700000

local macro "caller_area" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [visitArmArea,smallBranchArea,smallHeadChanges,entryChanges,
    smallSetupWrites,askPreparedWrites,MVTrace.Area.cells,smallRestChanges,queryAfterWrites,smallCopyWrites,
    SlideQuery.setupCells,MV.cursors,SlideQuery.copyWrites,numericalBank,smallCommitChanges,commitWrites,
    SlideQuery.recordCells,longBranchArea,longOpeningWrites,volumeWrites,layoutWrites,prepareWrites,afterShortWrites,
    receiveHeadWrites,restoreWrites,receiveWrites,Face.bankArea,show ctl=256 from rfl,Finset.mem_union,Finset.mem_erase,
    Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
   all_goals (try split) <;> omega))

private theorem arm_preserves_planes {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) {j : ℕ} (hj : j < d) :
    Safe (visitArmArea p B j) (visitPersistentFields p B j) := by
  let fp := p+2*m*d
  let cur := visitWork p B j
  let r := d-j
  have base := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at base
  have stop : (visitPlanesAt p B j).stop=cur := rfl
  obtain ⟨a,b,c,d',e,f,g,h,i,k,_⟩ := (visitTailPlaneOrder p B j)
  have orig : p+2*(m*d)=fp := by dsimp only [fp]; ring
  have heap := Mapped.basic_heap (p := askWork cur m r) (m := m) (d := r)
  have ask : cur < askWork cur m r := by unfold askWork; omega
  simp only [visitPersistentFields,safe_cons,safe_nil,and_true]
  repeat' apply And.intro
  all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
  all_goals dsimp only [fp,cur,r] at *
  all_goals by_cases short : d-j<4 <;> simp only [visitArmArea,short,ite_true,ite_false] <;> caller_area

private theorem arm_history_fields {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) {j : ℕ} (hj : j < d) {g z}
    (before : Known (visitHistoryFields p B j) g) (ret : visitArmReturn p B j z)
    (fr : SameOutside (visitArmArea p B j) g z) :
    Known (initialControls (p+2*m*d)++visitHistoryFields p B (j+1)) z := by
  let fp := p+2*m*d
  let cur := visitWork p B j
  have lo := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at lo
  have after : visitNode p B j+3 ≤ cur := visit_work_fresh p B j
  by_cases small : d-j < 4
  · simp only [visitArmReturn,small,ite_true] at ret
    obtain ⟨words,_⟩ := ret
    have hist := (known_append ..).mp words
    apply (known_append ..).mpr ⟨hist.1,?_⟩
    simp only [visitHistoryFields,visitLayouts,nextVisit,small,ite_true]
    exact ⟨hist.2.2.2.1,hist.2.2.2.2.1,hist.2.2.2.2.2.1,trivial⟩
  · simp only [visitArmReturn,small,ite_false] at ret
    have ctrl := ret.1
    apply (known_append ..).mpr ⟨?_,?_⟩
    · simp only [initialControls,known_cons,known_nil,and_true,reg,scalar_holds]
      exact ⟨ctrl 0,ctrl 1,ctrl 2,ctrl 3,ctrl 4,ctrl 5,ctrl 6⟩
    · change Known (visitHistoryFields p B (j+1)) z
      simp only [visitHistoryFields,visitLayouts,nextVisit,small,ite_false]
      apply transport _ fr before
      simp only [visitHistoryFields,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals apply (park_scalar ..).mpr
      all_goals simp only [visitArmArea,small,ite_false]
      all_goals dsimp only [fp,cur] at *; caller_area

theorem visitRetainedOnReturn {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) {j : ℕ} (hj : j < d)
    {g z y v : Memory} (input : Known (visitPersistentFields p B j++visitHistoryFields p B j) g)
    (ret : visitArmReturn p B j z) (fr : SameOutside (visitArmArea p B j) g z)
    (jump : SameOutside {ctl} z y) (closed : SameOutside (closeWrites (p+2*m*d) (visitNode p B j)) y v)
    (answer : Known (visitAnswerFields p B j) v)
    (doneAt : committedChunk (p+2*m*d) (visitRecord p B j) (visitLayouts B (p+2*m*d) j).chunks v) :
    Known (visitRetainedFields p B j) v := by
  let fp := p+2*m*d
  let n := visitNode p B j
  let l := visitLayouts B fp j
  let c := visitRecord p B j
  have base := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ n at base
  have orig : p+2*(m*d)=fp := by dsimp only [fp]; ring
  obtain ⟨a,b,cc,d',e,f,g',h,i,k,_⟩ := (visitTailPlaneOrder p B j)
  have prior := (known_append ..).mp input
  have kept := transport (arm_preserves_planes p B hp hj) fr prior.1
  have hist := arm_history_fields p B hp hj prior.2 ret fr
  have frame : SameOutside ({ctl} ∪ closeWrites fp n) z v :=
    (jump.mono Finset.subset_union_left).trans (closed.mono Finset.subset_union_right)
  let needs := visitPersistentFields p B j++(initialControls fp++visitHistoryFields p B (j+1))
  have good : Known needs v := by
    apply transport _ frame ((known_append ..).mpr ⟨kept,hist⟩)
    simp only [needs,visitPersistentFields,visitHistoryFields,initialControls,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
    all_goals simp [closeWrites,show ctl=256 from rfl,fp,n] <;> dsimp only [fp,n] at * <;> omega
  have size := congrArg List.length (visitLayouts_ok B fp (j+1) (by omega)).history
  change (chunkQueries (ClosedChunk.order (c::l.chunks))).length=(conditionPrefix B (j+1)).calls.length at size
  have count : (field fp 58 (conditionPrefix B (j+1)).calls.length).Holds v :=
    (scalar_holds ..).mpr (doneAt.2.trans (congrArg (fun a : ℕ => (a:ℤ)) size))
  have read := (known_append ..).mpr ⟨good,answer⟩
  have final := (show Known (field fp 58 (conditionPrefix B (j+1)).calls.length::(needs++visitAnswerFields p B j)) v from ⟨count,read⟩)
  apply known_of_subset _ final
  clear final read good answer count ret fr input jump closed kept hist prior
  intro x hit
  simp only [visitRetainedFields,visitCarryFields,needs,visitPersistentFields,visitHistoryFields,visitAnswerFields,initialControls,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,fp,visitNode] at hit ⊢
  tauto
end

def VisitSelectedReturn {m d} (w : Window) (p : ℕ) (B : Mat m d) (j : ℕ) :=
  ∀ g, VisitGate p B j g → ∃ y k, Steps w armText g y k ∧
    ∃ z, visitArmReturn p B j z ∧ SameOutside (visitArmArea p B j) g z ∧ SameOutside {ctl} z y

theorem visitCallerArrival_of_selected {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (branch : VisitSelectedReturn w p B j) : VisitCallerArrival w p B j := by
  intro v entry
  obtain ⟨u,k,pre,actual⟩ := entry.2.2
  obtain ⟨g,i,first,gate,carried⟩ := visitGateWithCarry p B hp ad hj w fit pre
  obtain ⟨y,l,arm,z,output,frame,jump⟩ := branch g gate
  obtain ⟨v',t,close,_,closed,hist⟩ := visit_commit_in p B hp ad hj w fit y (visit_arm_report p B hp hj (v := y) ⟨g,z,gate,output,frame,jump⟩)
  let left := code (seqs projectionParts)
  let middle := code (seqs routeParts)
  let tail : Text := .seq armText (code ConditionProgram.closeChunk)
  have assoc : Grid.Link.Equiv (.seq (.seq left middle) tail) visitUntilInstall := by
    change Grid.Link.Equiv _ (.seq left (.seq middle tail))
    intro pc
    simp only [Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc]
  obtain rfl : v=v' := uniqueMemory actual (Grid.Link.steps assoc (first.seq (arm.seq close)))
  exact visitRetainedOnReturn p B hp hj carried output frame jump closed (visitCommittedAnswer p B hp hj entry).1 hist

theorem visitNumerical_of_selected_and_lent {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w)
    (branch : VisitSelectedReturn w p B j) (body : VisitLentInstall w p B hp hj) :
    ∀ u, VisitInstallInput w p B j u → ∃ v k, Steps w (code (seqs visitNumericalParts)) u v k ∧
      bookedVisitFee p B j+k ≤ visitAllowance B j ∧ SameOutside (visitArea p B) u v ∧ beforeVisitDecrement p B j v := by
  have transaction := visitInstallTransaction_of_lent p B hp ad hj w fit (visitCallerArrival_of_selected p B hp ad hj w fit branch) body
  obtain ⟨tail,lift⟩ := reserve_visit_required p B ad hp hj
  exact visitNumerical p B hp ad hj w fit transaction (tail.trans fit.1) (lift.trans fit.1)
    (fun _ => (Kern4.reserveVisitLLL w p B ad hp fit hj).1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
