import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFrameStarts
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner PointerChart RuleReplay

def FixedRule (t : Text) (A : Finset ℕ) (xs ys : List Slice) (c : ℕ) :=
  FixedPaid t A (Known xs) (Known ys) c

replay_short_rule opening from SlideTourFrame.opening replacing [Paid => FixedPaid] := by
  intro m d k total l B U past hit
  exact FixedPaid.fromPlaced (SlideTourFrame.opening l B U past hit) (fun h st =>
    Starts.tour (SlideArena.tables l).high ((scalar_holds ..).mp h.1.1) st)

private def tags {m d} (l : SlideTour.Tables m d) (i : ℕ) : List FieldFact :=
  [⟨0,m,.nonneg⟩,⟨1,d,.nonneg⟩,⟨18,i,.nonneg⟩,⟨2,l.bp,.address⟩,⟨10,l.dst,.address⟩,
   ⟨11,l.work,.scratch⟩,⟨19,l.p,.scratch⟩,⟨20,l.q,.scratch⟩,⟨21,l.x,.scratch⟩,
   ⟨22,l.y,.scratch⟩,⟨23,l.left,.scratch⟩,⟨24,l.right,.scratch⟩]

replay_short_rule candidates from SlideTour.candidates replacing [PaidRule => FixedRule] := by
  intro m d l B P Q i old pk
  apply FixedPaid.fromPlaced (SlideTour.candidates l B P Q i old pk)
  intro u v w j h st
  apply Tour.checked (fp := l.fp) l.high _ st
  apply fieldRowOfReads l.high (tags l i) h
  · simp only [fieldWords,tags,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [tags,Floor.Valid] <;> (repeat' apply And.intro) <;> tour_layout l

replay_short_rule invokeSweep from SlideTourFrame.sweepText replacing [
  Paid => FixedPaid,SlideInstall.keepPaid => Invoke.keepPaid,SlideInvoke.transaction => Invoke.transaction,Paid.widen => widen]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
