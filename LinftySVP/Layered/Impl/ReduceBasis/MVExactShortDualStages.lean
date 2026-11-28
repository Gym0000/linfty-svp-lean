import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortDualInputTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortDualTailTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourNumeric

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Dual
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideDualMove PointerChart StageContract RuleReplay
open SlidePrimal (Layout)

extract_short_stage startSpec from SlideVisitV2.dual using start
extract_short_stage beforeSpec from SlideVisitV2.dual using pre
extract_short_stage childSpec from SlideVisitV2.dual using sub
extract_short_stage finishSpec from SlideVisitV2.dual using endAt

private def beforeFields {m d qs} (l : Layout m d qs) : List FieldFact :=
  [⟨0,m,.nonneg⟩,⟨1,d,.nonneg⟩,⟨2,l.bp,.address⟩,⟨11,work l,.scratch⟩,⟨18,Dpos l,.scratch⟩]
private def finishFields {m d qs} (l : Layout m d qs) : List FieldFact :=
  [⟨0,m,.nonneg⟩,⟨1,d,.nonneg⟩,⟨2,l.bp,.address⟩,⟨10,l.dst,.address⟩,
   ⟨11,work l,.scratch⟩,⟨18,Dpos l,.scratch⟩,⟨19,Upos l,.scratch⟩,⟨20,Vpos l,.scratch⟩,
   ⟨21,Cpos l,.scratch⟩,⟨22,Wpos l,.scratch⟩,⟨23,UVpos l,.scratch⟩]

replay_short_rule start from startSpec replacing [Paid => FixedPaid] := by
  intro m d qs o s hi B l visit
  exact FixedPaid.fromPlaced (startSpec o s B l visit) (fun h st =>
    Starts.dual (by primal_layout l) ((scalar_holds ..).mp h.1.1) st)

replay_short_rule before from beforeSpec replacing [Paid => FixedPaid] := by
  intro m d qs o s hi B l visit
  apply FixedPaid.fromPlaced (beforeSpec o s B l visit)
  intro u z w j pre st
  apply DualInput.checked (fp := l.fp) (by primal_layout l) _ st
  apply fieldRowOfReads (by primal_layout l) (beforeFields l) pre.1
  · simp only [fieldWords,beforeFields,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [beforeFields,Floor.Valid] <;> (repeat' apply And.intro) <;> dual_layout l

replay_short_rule finish from finishSpec replacing [Paid => FixedPaid] := by
  intro m d qs o s hi B l visit
  apply FixedPaid.fromPlaced (finishSpec o s B l visit)
  intro u z w j pre st
  apply DualTail.checked (fp := l.fp) (by primal_layout l) _ st
  apply fieldRowOfReads (by primal_layout l) (finishFields l) pre.1
  · simp only [fieldWords,finishFields,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [finishFields,Floor.Valid] <;> (repeat' apply And.intro) <;> dual_layout l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Dual
