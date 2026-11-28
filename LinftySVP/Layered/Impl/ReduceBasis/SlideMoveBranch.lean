import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveArithmetic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke

noncomputable def childFee {m d n hist} (o : Oracle) (l : Layout m d n hist) (A : Mat m n) (dual : Bool) :=
  if dual then SlideDualMove.fee o A l.child else SlidePrimal.fee o A l.child

theorem oneRecord {m n} (o : Oracle) (A : Mat m n) (dual : Bool) :
    (subRun o A dual).calls.length=1 ∧ SlidePort.wordsUsed (subRun o A dual).calls=n+2*(m*n) := by
  cases dual <;> simp [subRun,SlideHistory.primal_calls,SlideHistory.dualMove_calls,SlideHistory.record,
    SlidePort.wordsUsed,Nat.mul_assoc]

def bindings := SlideSingle.bindings 0 7 19 20
def chosen {m d n hist} (o : Oracle) (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (v : Memory) :=
  let r := subRun o (C5.block (C5.applyChange B U) i n) dual
  SlideMemory.Known (after l B U i dual r) v ∧ SlideDurable.Packed v (hist++r.calls) l.desc l.data

macro "move_call_bounds" l:ident : tactic => `(tactic|
  (try simp only [SlideSingle.region,Layout.child,SlidePrimal.Layout.rp,SlidePrimal.Layout.zp,
    prepArea,resumeArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   move_layout $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
