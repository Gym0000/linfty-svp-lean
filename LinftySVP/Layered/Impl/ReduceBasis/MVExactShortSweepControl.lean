import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSweepTable
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortMoveProvider

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Sweeps
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideArena PointerChart RuleReplay

structure FixedFrag (t : Text) (A : Finset ℕ) (P Q : Memory → Prop) : Prop where
  spec : Fragment t A P Q
  fixed : sourceFixed t P

replay_short_rule weaken from Fragment.weaken replacing [Fragment => FixedFrag] := by
  intro t D P Q f P' Q' pre post
  exact ⟨f.spec.weaken pre post,fun u h => f.fixed u (pre u h)⟩
replay_short_rule price from SlideStraightCost.paid replacing [Fragment => FixedFrag,Paid => FixedPaid] := by
  intros t D P Q c f ok; exact ⟨SlideStraightCost.paid f.spec ok,f.fixed⟩
replay_short_rule linked from SlideLink.paid replacing [Paid => FixedPaid] := by
  intros; apply FixedPaid.before <;> assumption
replay_short_rule skip from SlideSwitch.skip replacing [Fragment => FixedFrag] := by
  intros; refine ⟨SlideSwitch.skip _ _,fixedOfDirect (by rfl) _⟩
replay_short_rule reset from SlideSweep.resetPath replacing [Fragment => FixedFrag] := by
  intros; exact ⟨SlideSweep.resetPath _,fixedOfDirect (by rfl) _⟩
replay_short_rule prepare from SlideSweep.preparePath replacing [Fragment => FixedFrag] := by
  intros; exact ⟨SlideSweep.preparePath _ _ _ (by assumption),fixedOfDirect (by rfl) _⟩
replay_short_rule beginStep from SlideSweep.beginPath replacing [Fragment => FixedFrag] := by
  intros; exact ⟨SlideSweep.beginPath _,fixedOfDirect (by rfl) _⟩
replay_short_rule tick from SlideSweep.tickPath replacing [Fragment => FixedFrag] := by
  intros; exact ⟨SlideSweep.tickPath _,fixedOfDirect (by rfl) _⟩

private def prepTree : PointerChart.Tree := eval% (PointerChart.candidate (seqs SlideSweepFrame.putArgs) (fieldRow []))

replay_short_rule stage from SlideSweepFrame.stage replacing [Paid => FixedPaid] := by
  intro m d k total l B U s top i n fits
  have hi : 257 < sweepFp l := by tour_arena_bounds l
  apply FixedPaid.fromPlaced (SlideSweepFrame.stage l B U s top i n fits)
  intro u v w j h st
  apply borrowedFixed (T := prepTree.read) hi (by decide +kernel) (by decide +kernel) _ st
  apply fieldRowHolds hi []
  · exact ⟨(scalar_holds ..).mpr ((scalar_holds ..).mp h.1.1.1.1.1),trivial⟩
  · simp

private def openFacts {m d k total} (l : Layout m d k total) : List FieldFact :=
  [⟨1,d,.nonneg⟩,⟨5,k,.nonneg⟩,⟨3,l.up,.address⟩,⟨10,(tables l).p,.address⟩]

replay_short_rule opening from SlideSweepFrame.opening replacing [Paid => FixedPaid] := by
  intro m d k total l B U past hit top
  have hi : 257 < sweepFp l := by tour_arena_bounds l
  apply FixedPaid.fromPlaced (SlideSweepFrame.opening l B U past hit top)
  intro u z w j pre st
  apply Sweep.checked (fp := sweepFp l) hi _ st
  apply fieldRowOfReads hi (openFacts l) pre.1
  · simp only [fieldWords,openFacts,List.map_cons,List.map_nil]
    slide_read_sources
  · simp [openFacts,Floor.Valid] <;> (repeat' apply And.intro) <;> tour_arena_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Sweeps
