import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveProjectTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveTailTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourNumeric

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideMove PointerChart StageContract RuleReplay

extract_short_stage startSpec from SlideVisitV2.move using start
extract_short_stage projectSpec from SlideVisitV2.move using prep
extract_short_stage branchSpec from SlideVisitV2.move using selected
extract_short_stage finishSpec from SlideVisitV2.move using last

private def projectFields {m d n qs} (l : Layout m d n qs) (i : ℕ) : List FieldFact :=
  [⟨0,m,.nonneg⟩,⟨1,d,.nonneg⟩,⟨6,i,.nonneg⟩,⟨7,n,.nonneg⟩,⟨2,l.bp,.address⟩,⟨3,l.up,.address⟩,
   ⟨11,l.work,.scratch⟩,⟨18,l.cp,.scratch⟩,⟨19,l.ap,.scratch⟩]
private def finishFields {m d n qs} (l : Layout m d n qs) (i : ℕ) : List FieldFact :=
  [⟨0,m,.nonneg⟩,⟨1,d,.nonneg⟩,⟨6,i,.nonneg⟩,⟨7,n,.nonneg⟩,⟨2,l.bp,.address⟩,⟨3,l.up,.address⟩,
   ⟨10,l.dst,.address⟩,⟨11,l.work,.scratch⟩,⟨20,l.vp,.scratch⟩,⟨21,l.wp,.scratch⟩]

replay_short_rule start from startSpec replacing [Paid => FixedPaid] := by
  intro m d n qs o s hi l B U i side visit
  exact FixedPaid.fromPlaced (startSpec o s l B U i side visit) (fun h st =>
    Starts.move (by move_layout l) ((scalar_holds ..).mp h.1.1) st)

replay_short_rule project from projectSpec replacing [Paid => FixedPaid] := by
  intro m d n qs o s hi l B U i side visit
  apply FixedPaid.fromPlaced (projectSpec o s l B U i side visit)
  intro u z w j pre st
  apply MoveProject.checked (fp := l.fp) (by move_layout l) _ st
  apply fieldRowOfReads (by move_layout l) (projectFields l i) pre.1
  · simp only [fieldWords,projectFields,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [projectFields,Floor.Valid] <;> (repeat' apply And.intro) <;> move_layout l

replay_short_rule finish from finishSpec replacing [Paid => FixedPaid] := by
  intro m d n qs o s hi l B U i side visit
  apply FixedPaid.fromPlaced (finishSpec o s l B U i side visit)
  intro u z w j pre st
  apply MoveTail.checked (fp := l.fp) (by move_layout l) _ st
  apply fieldRowOfReads (by move_layout l) (finishFields l i) pre.1
  · simp only [fieldWords,finishFields,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [finishFields,Floor.Valid] <;> (repeat' apply And.intro) <;> move_layout l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Moves
