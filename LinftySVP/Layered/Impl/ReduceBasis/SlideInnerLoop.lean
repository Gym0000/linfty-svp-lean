import LinftySVP.Layered.Impl.ReduceBasis.SlideInnerPrefix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

def loopFp {m d k qs} (l : Layout m d k qs) := l.work+96
def loopWork {m d k qs} (l : Layout m d k qs) := loopFp l+96

def loopArea {m d k qs} (l : Layout m d k qs) (top : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico l.desc (l.desc+5*qs.length) ∪ Finset.Ico l.data l.zp ∪ Finset.Ico l.up l.cp ∪
    Finset.Ico (loopFp l) (loopFp l+80) ∪ Finset.Ico (loopFp l+87) top

def loopArgs {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel : ℕ) :=
  let f := loopFp l
  [reg 3 f,field f 0 m,field f 1 d,field f 2 l.bp,field f 3 l.up,field f 5 k,field f 9 fuel,
   field f 10 l.up,field f 11 (loopWork l),basis l.bp B]

def logWords {m d k qs} (l : Layout m d k qs) (fp : ℕ) (hist : List Query) :=
  [field fp 14 (l.desc+5*hist.length),field fp 15 (l.data+SlidePort.wordsUsed hist),field fp 16 hist.length]

def loopEntry {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel : ℕ) (U : Change d) :=
  loopArgs l B fuel++[field (loopFp l) 14 l.desc,field (loopFp l) 15 l.data,field (loopFp l) 16 0,change l.up U]

def payloadWords {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel : ℕ)
    (U : Change d) (hist : List Query) (pk : ℕ) :=
  loopArgs l B fuel++[change l.up U,field (loopFp l) 13 pk,field (loopFp l) 17 0,field (loopFp l) 40 0,
    field (loopFp l) 41 1,reg 4 0,reg 5 0,reg 6 0,reg 7 0]++logWords l (loopFp l) hist

def emptyLedger : Ledger := ⟨0,[],0⟩

macro "loop_frame_bounds" l:ident : tactic => `(tactic|
  (try simp only [loopArea,loopFp,loopWork,SlideNested.startArea,copyWrites,fieldWrites,SlideDescriptors.bank,
    SlideFuel.controls,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at *
   short_layout $l))
macro "loop_frame_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; loop_frame_bounds $l)
    | (apply park_plane; intro _ _ _; loop_frame_bounds $l)))

/-- The concrete loop state keeps the current coefficient matrix, fixed parent
fields, four parked low registers, packed query prefix and both live cursors. -/
def view {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel top : ℕ) : SlideFuel.View d where
  area := loopArea l top
  within := by intro i hi; loop_frame_bounds l
  payload U hist pk := SlideShort.WithHistory l (payloadWords l B fuel U hist pk) hist
  stable := by
    intro U hist pk u v fr h
    have safe : Safe SlideFuel.controls (payloadWords l B fuel U hist pk) := by
      simp only [payloadWords,loopArgs,logWords,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals loop_frame_bounds l
    refine ⟨transport safe fr h.1,SlideDurable.keep fr ?_ h.2⟩
    intro i hi
    simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
    loop_frame_bounds l

def enterLoop := [SlideCalls.enterNested,SlideMatrices.copyMat 1 1 3 10,SlideWorkspace.get 9 8,SlideWorkspace.get 12 216]
def enterFee (d : ℕ) := 26+(SlideFrameCopy.copyFee (2*(d*d))+(3+(3+0)))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· loop_frame_reads l); (· intro j hi; dsimp only [f] at *; loop_frame_bounds l)))
set_option hygiene false in local macro "stp2 " t:term : tactic =>
  `(tactic| (apply $t; (· dsimp only [f] at *; loop_frame_reads l); (· intro j hi; loop_frame_bounds l)))
theorem startLoop {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel top : ℕ) (U : Change d) :
    Paid (seqs enterLoop) (loopArea l top) (SlideMemory.Known (loopEntry l B fuel U))
      (SlideFuel.marked (view l B fuel top) U emptyLedger fuel) (enterFee d) := by
  let f := loopFp l
  let result := payloadWords l B fuel U [] 0++[reg 216 0,reg 8 fuel,reg 9 0]
  have hf : 257<f := by dsimp [f,loopFp]; short_layout l
  have endU : l.up+2*(d*d) ≤ f := by dsimp [f,loopFp]; short_layout l
  have up : 257<l.up := by short_layout l
  have go : PaidRule (seqs enterLoop) (loopArea l top) (loopEntry l B fuel U) result (enterFee d) := by
    apply startPaid
    stp advancePaid (SlideNested.enter f hf)
    stp advancePaid (paidCopyPlane (SlideWire.changeGrid U) f 1 1 3 10 l.up l.up hf up up
      (Or.inl (by omega)) (by decide) (by decide) (Or.inl le_rfl))
    stp2 advancePaid (SlideStraightCost.paid (loadField f 9 fuel 8 hf) (show SlideStraightCost.price (SlideWorkspace.get 9 8)=some 3 from rfl))
    stp2 advancePaid (SlideStraightCost.paid (loadField f 12 0 216 hf) (show SlideStraightCost.price (SlideWorkspace.get 12 216)=some 3 from rfl))
    apply finishPaid
    dsimp only [f,result,payloadWords,logWords,List.length_nil,SlidePort.wordsUsed,List.map_nil,List.sum_nil,Nat.add_zero,Nat.mul_zero]
    loop_frame_reads l
  apply go.widen (fun _ h => h) _ le_rfl
  intro u h
  obtain ⟨payload,regs⟩ := (known_append _ _ u).mp h
  exact ⟨⟨⟨payload,trivial⟩,(scalar_holds ..).mp regs.1,(scalar_holds ..).mp regs.2.1⟩,Or.inl ((scalar_holds ..).mp regs.2.2.1)⟩

def loopReturn {m d k qs} (l : Layout m d k qs) (r : Run (Change d)) :=
  let f := loopFp l
  [reg 3 f,field f 12 r.localOps,field f 13 r.peak,field f 17 0,change l.up r.out]++logWords l f r.calls

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
