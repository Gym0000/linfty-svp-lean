import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortInnerLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelCheckedLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner StageContract PointerChart

extract_short_stage finalStore from SlideInner.countedLoopV2 using last

private def start : Row := [(3,PointerChart.frame 0),(258,⟨.nonneg,.any,false⟩),
  (260,⟨.address,.any,false⟩),(267,⟨.address,.any,false⟩)]
private def startCode := seqs enterLoop
private def propose (t : Text) (s : Row) := let a := inferBorrowed (fragment ctl (lowered t) 0) s
  PointerChart.pack a a.size.size 0 1
private def startTree : PointerChart.Tree := eval% (propose startCode start)
private def finishCode : Text := .seq (SlideWorkspace.put 12 216) .skip
private def finishTree : PointerChart.Tree := eval% (propose finishCode [(3,PointerChart.frame 0)])

theorem startFixed {m d k qs} (l : Layout m d k qs) (B : Mat m d) (fuel : ℕ) (U : Change d)
    {u z w j} (h : Known (SlideInner.loopEntry l B fuel U) u) (st : Steps w startCode u z j) :
    PlacedFixed startCode u j := by
  let f := loopFp l
  have hi : 257 < f := by dsimp [f,loopFp]; short_layout l
  apply borrowedFixed (T := startTree.read) hi (by decide +kernel) (by decide +kernel) _ st
  change Row.Holds f start u
  have vals : Known [reg 3 f,field f 1 d,field f 3 l.up,field f 10 l.up] u := by
    apply Journal.read (j := Journal.entry (SlideInner.loopEntry l B fuel U)) (fun _ hit => known_of_mem h hit)
    slide_read_sources
  simp only [known_cons,known_nil,and_true,field,reg,scalar_holds] at vals
  intro i v hit _
  simp only [start,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals simp [loc,Value.Valid,Tag.Valid,Floor.Valid,PointerChart.frame]
  all_goals short_layout l

theorem storeFixed {fp : ℕ} {u z w k} (hi : 257 < fp) (atFrame : u 3=(fp:ℤ)) (st : Steps w finishCode u z k) :
    PlacedFixed finishCode u k := by
  apply borrowedFixed (T := finishTree.read) hi (by decide +kernel) (by decide +kernel) _ st
  exact Call.registerFrameRow hi (by decide) atFrame

theorem loopFixed {m d k qs} (o : Oracle) (t : Text) (l : Layout m d k qs) (B : Mat m d)
    (fuel top : ℕ) (U : Change d) (capacity : (C5.slideLoop o B k fuel U).calls.length ≤ qs.length ∧
      SlidePort.wordsUsed (C5.slideLoop o B k fuel U).calls ≤ SlidePort.wordsUsed qs)
    (cost : ℕ → Change d → SlideSteps.Ledger → ℕ)
    (measured : SlideFuel.Measured o B k (view l B fuel top) (SlideVisitV2.oneTourText t) cost fuel U emptyLedger)
    (checked : Verified o B k (view l B fuel top) (SlideVisitV2.oneTourText t) cost fuel U emptyLedger) :
    sourceFixed (SlideVisitV2.slideLoopText t) (Known (SlideInner.loopEntry l B fuel U)) := by
  have a := FixedPaid.fromPlaced (startLoop l B fuel top U) (fun h st => startFixed l B fuel U h st)
  have b := controller o B k (view l B fuel top) (SlideVisitV2.oneTourText t) cost fuel U emptyLedger checked
  have c := FixedPaid.fromPlaced (finalStore o t l B fuel top U capacity cost measured) (by
    intro u z w j hu st
    have reg₃ := (scalar_holds ..).mp hu.1.1.1
    exact storeFixed (fp := loopFp l) (by dsimp [loopFp]; short_layout l) reg₃ st)
  exact (a.before (b.seq c)).fixed

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Tours
