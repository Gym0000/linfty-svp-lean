import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepMove
import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepReserve

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

def initialLedger (hist : List Query) : Ledger := ⟨0,hist,0⟩
def inputs {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query) :=
  let f := sweepFp l
  [reg 3 f,field f 0 m,field f 1 d,field f 2 l.bp,field f 3 l.up,field f 5 k,field f 10 (tables l).p,
   field f 11 (moveFp l),field f 14 (l.desc+5*past.length),field f 15 (l.data+SlidePort.wordsUsed past),
   field f 16 past.length,basis l.bp B,change l.up U]
def exitWords {m d k total} (l : Layout m d k total) (past : List Query) (r : Run (Change d)) :=
  let f := sweepFp l
  let qs := past++r.calls
  [reg 3 f,field f 12 r.localOps,field f 13 r.peak,field f 14 (l.desc+5*qs.length),
   field f 15 (l.data+SlidePort.wordsUsed qs),field f 16 qs.length,field f 17 0,change (tables l).p r.out]
def openTexts := [SlideCalls.enterNested,SlideMatrices.copyMat 1 1 3 10,SlideWorkspace.get 1 4,SlideWorkspace.get 5 5]
def openArea {m d k total} (l : Layout m d k total) :=
  SlideNested.startArea (sweepFp l) ∪ copyWrites (sweepFp l) (tables l).p (2*(d*d)) ∪ {155,4,5}

macro "sweep_open_bounds" l:ident : tactic => `(tactic|
  (try simp only [openArea,SlideNested.startArea,copyWrites,fieldWrites,SlideDescriptors.bank,SlideDurable.words,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   sweep_frame_bounds $l))
macro "sweep_open_reads" l:ident : tactic => `(tactic|
  (slide_read_sources
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
   all_goals sweep_open_bounds $l))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· dsimp only [f] at *; sweep_open_reads l); (· intro i h; sweep_open_bounds l)))
theorem opening {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query)
    (fits : SlideArena.Prefix past total) (top : ℕ) :
    Paid (seqs openTexts) (area l top) (SlideShort.WithHistory l (inputs l B U past) past)
      (SlideSweep.base (view l B top) k U (initialLedger past)) (SlideSweep.frameReserve d) := by
  let f := sweepFp l
  let z := initialLedger past
  let exit := payload l B U z++[reg 4 d,reg 5 k]
  have hf : 257<f := by dsimp [f]; tour_arena_bounds l
  have pastTop := fits.count
  have pastData := fits.data
  have raw : PaidRule (seqs openTexts) (openArea l) (inputs l B U past) exit (26+(SlideFrameCopy.copyFee (2*(d*d))+(3+(3+0)))) := by
    apply startPaid
    apply advancePaid (SlideNested.enter f hf)
    · slide_read_sources
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    apply advancePaid (paidCopyPlane (SlideWire.changeGrid U) f 1 1 3 10 l.up (tables l).p hf (by tour_arena_bounds l)
      (by tour_arena_bounds l) (Or.inl (by dsimp [f]; tour_arena_bounds l)) (by decide) (by decide) (Or.inr (by tour_arena_bounds l)))
    · dsimp only [f] at *; sweep_open_reads l
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    stp advancePaid (SlideStraightCost.paid (loadField f 1 d 4 hf) (ok := rfl))
    stp advancePaid (SlideStraightCost.paid (loadField f 5 k 5 hf) (ok := rfl))
    exact finishPaid (by dsimp only [f] at *; sweep_open_reads l)
  apply (SlideInstall.keepPaid raw (E := area l top) (by intro i h; sweep_open_bounds l)
    (P' := SlideShort.WithHistory l (inputs l B U past) past) (fun _ h => h.1) ?_).widen (fun _ h => h) (fun _ h => h)
    (by unfold SlideSweep.frameReserve; omega)
  intro u v pre fr res
  obtain ⟨data,regs⟩ := (known_append _ _ v).mp res
  exact ⟨⟨data,SlideDurable.keep fr (by intro i hi; change i∈SlideDurable.words l.desc l.data past at hi; sweep_open_bounds l) pre.2⟩,
    (scalar_holds ..).mp regs.1,(scalar_holds ..).mp regs.2.1⟩

private theorem observe {m d k total} (l : Layout m d k total) (B : Mat m d) (past : List Query) (r : Run (Change d))
    {top u} (h : SlideSweep.base (view l B top) k r.out ((initialLedger past).afterRun r) u) :
    SlideShort.WithHistory l (exitWords l past r) (past++r.calls) u := by
  obtain ⟨⟨ctx,log⟩,_,_⟩ := h
  change SlideMemory.Known (payload l B r.out ((initialLedger past).afterRun r)) u at ctx
  let z : Ledger := ⟨r.localOps,past++r.calls,r.peak⟩
  have same : (initialLedger past).afterRun r=z := by simp [initialLedger,Ledger.afterRun,z]
  rw [same] at ctx
  exact ⟨Journal.read (j := Journal.entry (payload l B r.out z)) (fun _ hit => known_of_mem ctx hit) (by slide_read_sources),log⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
