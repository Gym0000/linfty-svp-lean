import LinftySVP.Layered.Impl.ReduceBasis.SlideTourTables

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def selectTexts := [SlideWorkspace.get 23 170,SlideWorkspace.get 24 171,SlideWorkspace.get 18 172,
  SlideWorkspace.get 1 161,decision,SlideWorkspace.put 17 9,branchText]
def selectArea {m d} (l : Tables m d) := insert 9 (insert (l.fp+17) (chooseArea l))
def selectFee (d : ℕ) := 39+SlideFrameCopy.copyFee (2*(d*d))
def prepared {m d} (l : Tables m d) (i : ℕ) (P Q : Change d) (X Y : Mat m d) :=
  header l i++[change l.p P,change l.q Q,basis l.left (SlideGram.squareRow X),basis l.right (SlideGram.squareRow Y)]

macro "tour_select_bounds" l:ident : tactic => `(tactic|
  (try simp only [selectArea,chooseArea,copyWrites,fieldWrites,SlideDescriptors.bank,scratch,SlideSteps.Fragment,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at *
   tour_layout $l))
macro "tour_select_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; tour_select_bounds $l)
    | (apply park_plane; intro _ _ _; tour_select_bounds $l)))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· tour_select_reads l); (· intro i hi; tour_select_bounds l)))
set_option hygiene false in local macro "stp2 " t:term : tactic =>
  `(tactic| (apply $t; (· tour_select_reads l); (· intro j hi; tour_select_bounds l)))
/-- Finish a tour with the comparison of the two real square tables, store its
flag in the caller's frame, and copy the selected full coefficient matrix. -/
theorem selectPaid {m d} (l : Tables m d) (i : ℕ) (P Q : Change d) (X Y : Mat m d) :
    let b := flag X Y i
    PaidRule (seqs selectTexts) (selectArea l) (prepared l i P Q X Y)
      [field l.fp 17 b.toNat,change l.dst (if b then Q else P)] (selectFee d) := by
  intro b
  rw [show selectFee d=3+(3+(3+(3+(21+(3+(3+SlideFrameCopy.copyFee (2*(d*d))+0)))))) by unfold selectFee; omega]
  apply startPaid
  stp advancePaid (SlideStraightCost.paid (loadField l.fp 23 l.left 170 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 23 170)=some 3 from rfl))
  stp advancePaid (SlideStraightCost.paid (loadField l.fp 24 l.right 171 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 24 171)=some 3 from rfl))
  stp advancePaid (SlideStraightCost.paid (loadField l.fp 18 i 172 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 18 172)=some 3 from rfl))
  stp advancePaid (SlideStraightCost.paid (loadField l.fp 1 d 161 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 1 161)=some 3 from rfl))
  stp2 advancePaid (normRead X Y l i)
  stp2 advancePaid (SlideStraightCost.paid (store l.fp 17 b.toNat 9 (by decide))
    (show SlideStraightCost.price (SlideWorkspace.put 17 9)=some 3 from rfl))
  stp2 advancePaid (choosePaid l P Q b)
  exact finishPaid (by tour_select_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
