import LinftySVP.Layered.Impl.ReduceBasis.SlideVisitAreaV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideDualMove
open SlidePrimal (Layout)

def dualMoveText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.dualMove s) t

def moveAtText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.moveAt s) t

def sweepMoveText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.sweepMove s) t

def primalSweepText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.primalSweep s) t

def tourText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.tour s) t

def oneTourText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.oneTour s) t

def slideLoopText (t : Text) : Text :=
  oracle_text% (fun s : SlideOracle.Interface (@basicMV) => SlideProgram.slideLoop s) t

def dualCallArea {m d hist} (hi : ℕ → ℕ) (l : Layout m d hist) :=
  prepArea (work l) ∪ SlideSingle.region (child l) (primalTop hi (child l)) ∪ resumeArea l.fp

def dualTop {m d hist} (hi : ℕ → ℕ) (l : Layout m d hist) :=
  max (work l+96) (max (primalTop hi (child l)) (lastTop l))

private theorem primalStep {m d hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (B : Mat m d) (l : Layout m d hist) (vst : Visit s hi (reverseDual B)) :
    let D := reverseDual B
    let q := C5.primal o D
    Paid ((SlideCalls.invoke (SlidePrimalV2.text s.code) (SlideSingle.bindings 0 1 18 19))) (dualCallArea hi l) (fun u => SlideMemory.Known (before l B) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (fun v => SlideMemory.Known (after o B l) v ∧ SlideDurable.Packed v (hist++q.calls) l.desc l.data)
      (73+(SlidePrimal.fee o D (child l)+SlideOracleV2.extra D)+63) := by
  intro D q
  let c := child l
  have count : q.calls.length=1 := by simp [q,SlideHistory.primal_calls]
  have size : SlidePort.wordsUsed q.calls=d+2*(m*d) := by simp [q,SlideHistory.primal_calls,SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]
  have go := SlideSingle.invoke c D q (SlidePrimalV2.text s.code) l.fp 0 1 18 19 (arithmeticFee (firstWidth B)) (firstWidth B)
    (primalTop hi c) (SlidePrimal.fee o D c + SlideOracleV2.extra D) SlideShort.low (by dual_layout l)
    (by change l.fp+96 ≤ work l; dual_layout l) (by change l.zp+d+2*(m*d) ≤ l.fp; dual_layout l)
    ⟨by change 257<Upos l; dual_layout l,Or.inr (by change l.fp+96 ≤ Upos l; dual_layout l)⟩
    (by decide) (by decide) (by decide) (by decide) count size (primal o s D c vst)
  apply SlideInstall.keepPaid go (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (before l B)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    have all := Journal.record (j := Journal.entry (before l B)) (fun _ hit => known_of_mem h.1 hit) fr out.1
    refine ⟨Journal.read all ?_,out.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals change SameOutside (dualCallArea hi l) u v at fr
    all_goals dsimp only [c,child] at *; simp only [dualCallArea] at *; dual_call_bounds l

/-- The dual move on a nested projected basis, from arbitrary old history.
The first call computes the reverse dual, the selected primal updates the log,
and the real return-dual, LLL, product and tidy publish the change. -/
theorem dual {m d hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (B : Mat m d) (l : Layout m d hist) (vst : Visit s hi (reverseDual B)) :
    Paid (dualMoveText s.code) (SlideSingle.region l (dualTop hi l)) (SlidePrimal.entry l B)
      (SlideSingle.returned l (C5.dualMove o B)) (SlideDualMove.fee o B l + SlideOracleV2.extra (reverseDual B)) := by
  let E := SlideSingle.region l (dualTop hi l)
  let q := C5.primal o (reverseDual B)
  have t₁ : work l+96 ≤ dualTop hi l := le_max_left ..
  have t₂ : primalTop hi (child l) ≤ dualTop hi l := (le_max_left ..).trans (le_max_right ..)
  have t₃ : lastTop l ≤ dualTop hi l := (le_max_right ..).trans (le_max_right ..)
  have numerical := numericalRoom (work l) m d
  have sz : SizePass.limit (work l) m d=LLL.uBase (work l) m d := rfl
  have pass : LLL.limit (work l) m d ≤ lastTop l := le_max_left ..
  have start := SlideInstall.keepPaid (openFrame l B) (E := E) (by
    intro i hi
    simp only [E,startArea,SlideNested.startArea,allocArea,SlideSingle.region,SlideDescriptors.bank,Finset.mem_union,
      Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *; dual_layout l)
    (fun _ h => h) (fun _ _ _ _ h => h)
  have pre : Paid (seqs beforeTexts) E (SlideDualMove.ready l B)
      (fun v => SlideMemory.Known (before l B) v ∧ SlideDurable.Packed v hist l.desc l.data) (beforeFee l B) := by
    apply SlideInstall.keepPaid (beginDual l B) (by intro j hi; dsimp [E,SlideSingle.region]; dual_num_bounds l)
      (fun _ h => h.1)
    intro u v h fr out; refine ⟨out,SlideDurable.keep fr ?_ h.2⟩
    intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi; dual_num_bounds l
  have sub := SlideInstall.keepPaid (primalStep o s B l vst) (E := E)
    (by intro j hi; dsimp only [E]; simp only [dualCallArea] at *; dual_call_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have endAt : Paid (seqs lastTexts) E (fun u => SlideMemory.Known (after o B l) u ∧ SlideDurable.Packed u (hist++q.calls) l.desc l.data)
      (SlideSingle.returned l (C5.dualMove o B)) (SlideBudget.actual (finish o B l)) := by
    apply SlideInstall.keepPaid ((SlideBudget.paid_iff (finish o B l) _).mpr le_rfl)
      (by intro j hi; dsimp [E,SlideSingle.region]; dual_last_bounds l) (fun _ h => h.1)
    intro u v h fr out
    have calls : (C5.dualMove o B).calls=q.calls := by rw [model]
    refine ⟨out,?_⟩; rw [calls]
    apply SlideDurable.keep fr _ h.2
    intro i hi
    have len : (hist++q.calls).length=hist.length+1 := by simp [q,SlideHistory.primal_calls]
    have amount : SlidePort.wordsUsed (hist++q.calls)=SlidePort.wordsUsed hist+d+2*(m*d) := by
      rw [SlideDurable.used_append]; simp [q,SlideHistory.primal_calls,SlideHistory.record,SlidePort.wordsUsed,Nat.add_assoc,Nat.mul_assoc]
    simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,amount] at hi
    dual_last_bounds l
  have tail := SlideLink.paid beforeTexts _ pre (sub.seq endAt)
  have go := SlideLink.paid (SlideCalls.enterNested::allocs.map SlideFrame.Action.text) _ start tail
  exact go.widen (fun _ h => h) (fun _ h => h) (by
    change 188+(beforeFee l B+((73+(SlidePrimal.fee o (reverseDual B) (child l)+SlideOracleV2.extra (reverseDual B))+63)+SlideBudget.actual (finish o B l)))≤
      188+beforeFee l B+(73+SlidePrimal.fee o (reverseDual B) (child l)+63)+SlideBudget.actual (finish o B l)+SlideOracleV2.extra (reverseDual B); omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
