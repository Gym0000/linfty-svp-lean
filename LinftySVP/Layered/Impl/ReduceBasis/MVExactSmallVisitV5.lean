import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallHeadV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)
open private SlideQuery.copyWrites from LinftySVP.Layered.Impl.ReduceBasis.SlideBorrowCopy
set_option maxHeartbeats 2300000

def smallDoneWords {m d} (D : Mat m d) (fp rp old pk : ℕ) :=
  let q := query (@basicMV) D
  initialControls fp++[field fp 12 (old+q.localOps),field fp 13 (max pk q.peak),field fp 14 (rp+5),
    field fp 15 (askWork rp m d),field fp 16 1,field fp 21 (rp+5),field fp 75 1,
    field fp 76 rp,field fp 11 (askWork rp m d),coeff (rp+5) q.out]
def smallVisitResult {m d} (D : Mat m d) (fp rp old pk : ℕ) (v : Memory) :=
  Known (smallDoneWords D fp rp old pk) v ∧ SlideDurable.Stored rp (rp+5) (SlideHistory.record (@basicMV) D) v
def smallCommitChanges (fp rp : ℕ) := commitWrites fp rp ∪ {152,155,fp+75}
def smallRestChanges (fp rp d : ℕ) := queryAfterWrites rp d ∪ smallCommitChanges fp rp

local macro "kept_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [queryAfterWrites,smallCopyWrites,MV.cursors,SlideQuery.copyWrites,
    SlideQuery.setupCells,numericalBank,SlideQuery.recordCells,Face.bankArea,RegisterBounds.holes,
    smallCommitChanges,commitWrites,show ctl=256 from rfl] at * <;> omega))
local macro "kept_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; kept_bounds)
    | (apply parkCoeff; intro i lo hi; kept_bounds)
    | (apply park_plane; intro i lo hi; kept_bounds)))

private theorem commit_recorded {m d} (D : Mat m d) (fp rp old pk : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ rp) :
    let p := askWork rp m d
    let q := query (@basicMV) D
    Paid (.seq (code (seqs (SlideAsk.returnTexts 0 55 21))) (code (seqs [SlideWorkspace.move 75 16])))
      (smallCommitChanges fp rp) (Known (recordedArgs D fp rp p++callFrame D fp rp old pk))
      (smallVisitResult D fp rp old pk) (87+(6+0)) := by
  intro p q
  let recordWords := [field rp 0 m,field rp 1 d,field rp 2 (rp+5+d),field rp 3 (rp+5),
    field rp 4 (basicMV D).work,coeff (rp+5) q.out,SlideMemory.basis (rp+5+d) D]
  let output := smallDoneWords D fp rp old pk++recordWords
  have run : PaidRule (.seq (code (seqs (SlideAsk.returnTexts 0 55 21))) (code (seqs [SlideWorkspace.move 75 16])))
      (smallCommitChanges fp rp) (recordedArgs D fp rp p++callFrame D fp rp old pk) output (87+(6+0)) := by
    apply startPaid
    apply advancePaid (small_parent_commit fp rp m d old pk q.localOps q.peak hf fresh)
    · dsimp only [commitArgs,recordedArgs,q,callFrame,askSaved]; kept_reads
    · exact Finset.subset_union_left
    apply advancePaid (SlideStraightCost.paid (move_parent fp 75 16 1 hf) (show _=some 6 from rfl))
    · unfold commitResult initialControls; kept_reads
    · exact Finset.subset_union_right
    apply finishPaid
    dsimp only [output,smallDoneWords,recordWords,commitResult,initialControls,callFrame,recordedArgs,q,askSaved]
    simp only [List.cons_append,List.nil_append]
    kept_reads
  apply run.widen (fun _ h => h) _ le_rfl
  intro v h
  obtain ⟨fields,header⟩ := (known_append ..).mp h
  refine ⟨fields,?_⟩
  simp only [recordWords,known_cons,known_nil,and_true,field,scalar_holds,Nat.add_zero] at header
  obtain ⟨height,rank,basisPtr,answerPtr,work,answer,basis⟩ := header
  exact ⟨⟨height,rank,basisPtr,answerPtr,work⟩,answer,basis⟩

theorem small_rest {m d} (D : Mat m d) (fp rp old pk : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ rp) :
    Paid smallQueryRest (smallRestChanges fp rp d) (smallAfterBasic D fp rp old pk) (smallVisitResult D fp rp old pk)
      (SlideQuery.overhead D (basicMV D).out+(87+(6+0))) := by
  let p := askWork rp m d
  let Q := Known (recordedArgs D fp rp p++callFrame D fp rp old pk)
  have first : Paid (code (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode)))
      (smallRestChanges fp rp d) (smallAfterBasic D fp rp old pk) Q (SlideQuery.overhead D (basicMV D).out) := by
    apply SlideInstall.keepPaid (query_after_basic D fp rp p (by omega) (by (dsimp [p,askWork]; omega))) Finset.subset_union_left
    · intro u h
      exact ⟨((known_append ..).mp h.1).1,h.2⟩
    · intro u v h fr out
      refine (known_append ..).mpr ⟨out,transport ?_ fr ((known_append ..).mp h.1).2⟩
      simp only [callFrame,askSaved,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first
        | (apply (park_scalar ..).mpr; kept_bounds)
        | (apply park_plane; intro i lo hi; kept_bounds)
  exact first.seq (SlideInstall.keepPaid (commit_recorded D fp rp old pk hf fresh) Finset.subset_union_right
    (fun _ h => h) (fun _ _ _ _ h => h))

/-- The actual small branch, through the committed singleton descriptor, the
durable coefficient and basis, the two parent ledger fields, and the final
move of the count to slot 75. The only extra register condition is on the
ordinary basic kernel itself. -/
theorem small_visit_paid {m d} (D : Mat m d) (fp rp src old pk : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ rp)
    (buf : Buffer fp rp src (2*(m*d))) (ad : SlideOracleV2.Admissible D) (basic : SlideOracleV2.BasicResources)
    (protect : KeepsControls Mapped.basicCode (Represents (facts (Rank.seed (askWork rp m d) D)))) :
    let cap := (query (@basicMV) D).work+SlideOracleV2.extra D
    Paid (code (ConditionProgram.shortCall Mapped.basicCode)) (smallHeadChanges fp rp m d ∪ smallRestChanges fp rp d)
      (Known (smallVisitArgs D fp rp src old pk)) (smallVisitResult D fp rp old pk)
      (((55+askSetupCost m d)+cap)+(SlideQuery.overhead D (basicMV D).out+(87+(6+0)))) := by
  intro cap
  apply paid_relink (small_query_split Mapped.basicCode)
  exact (SlideInstall.keepPaid (small_head_kept D fp rp src old pk hf fresh buf ad basic protect) Finset.subset_union_left
    (fun _ h => h) (fun _ _ _ _ h => h)).seq (SlideInstall.keepPaid (small_rest D fp rp old pk hf fresh) Finset.subset_union_right
      (fun _ h => h) (fun _ _ _ _ h => h))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
