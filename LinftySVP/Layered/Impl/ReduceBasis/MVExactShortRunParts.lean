import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunFrame
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOpening

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort
open ConditionBank (code virtual Aligned)
open ArrayAudit (facts)

private theorem clearPhase {w : Window} {E : Finset ℕ} {fp : ℕ} (room : ShortBank.FrameRoom w E fp)
    (P : Memory → Prop) : ShortBank.Phase w E (Layered.block zeroOps) P := by
  have hi := room.high
  have cap := room.room
  apply ShortBank.blockPhase (by change 256 < _; omega)
  intro u _
  have owned (i : ℕ) (h : i ∈ Face.bankArea) : i ∈ E := room.bank h
  simp [zeroOps,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,memoryAddresses,operands,
    ShortBank.touches,ConditionBank.FixedAccess,Op.writeAddress,show bits (0:ℤ)=0 from rfl,
    ConditionBank.number]
  repeat' apply And.intro
  all_goals first | apply owned _ (by decide) | omega

/-- The actual 107-instruction opening, on both bank assignments in the caller window. -/
theorem short_opening_in {m d} (D : Mat m d) (child : ℕ) (high : 257<child)
    (ad : SlideOracleV2.Admissible D) (w : Window) (fit : (shortBudget child D).fits w) :
    ShortBank.Phase w (Face.bankArea ∪ Finset.Ico child (shortBudget child D).top)
      (seqs openingTexts) (Represents (facts (SlidePort.seed child (Mapped.shortArgs D) .shortVia))) := by
  let a := Mapped.shortArgs D
  let l := canonical (@basicMV) a child high
  let h := SlidePort.fields child a .shortVia
  let b := SlideFrame.beginAction
  let A := SlideFrame.actions allocs
  let E := Face.bankArea ∪ Finset.Ico child (shortBudget child D).top
  have bound : l.work+672+_+_ ≤ (shortBudget child D).top := short_layout_room D child high ad
  have small : child+96 ≤ l.work := by change l.fp+96 ≤ l.work; short_layout l
  have endAt : (shortBudget child D).top ≤ w.hi := fit.1
  have work : l.work+96 ≤ w.hi := by omega
  have room : ShortBank.FrameRoom w E child :=
    ⟨high,by omega,Finset.subset_union_left,(Finset.Ico_subset_Ico le_rfl (by omega)).trans Finset.subset_union_right⟩
  have k : half d ≤ d := by unfold half; omega
  obtain ⟨_,mh,dh,_,_⟩ := short_window_room D child high ad w fit
  have h0 : h 0=some (m:ℤ) := rfl
  have h1 : h 1=some (d:ℤ) := rfl
  have h5 : h 5=some (half d:ℤ) := rfl
  have h11 : h 11=some (l.up:ℤ) := rfl
  have ready : (SlideFrame.Action.seq b A).ready h := by
    refine ⟨by simp [b,SlideFrame.beginAction,SlideFrame.actions,SlideFrame.Action.ready,SlideCalls.frameWords],?_⟩
    apply (SlideInstall.initialized A ({0,1,5,11} : Finset ℕ) (b.eval h) ?_ (by decide)).1
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with (rfl|rfl|rfl|rfl) <;> exact SlideFrame.present_nat rfl
  have size : ShortPage.ActionBound w.hi (.seq b A) h := by
    have parts : l.work=l.up+2*(d*d)+2*(m*d)+2*(m*half d) := rfl
    simp [ShortPage.ActionBound,b,A,SlideFrame.beginAction,allocs,SlideFrame.actions,SlideFrame.matrix,
      SlideFrame.allocate,SlideFrame.Action.eval,SlideFrame.number,Put,SlideFrame.Bin.natValue,h0,h1,h5,h11]
    repeat' apply And.intro <;> omega
  have lin : ShortBank.linear (.seq b A) := by
    simp [ShortBank.linear,b,A,SlideFrame.beginAction,allocs,SlideFrame.actions,SlideFrame.allocate,SlideFrame.matrix]
  have reset := clearPhase room (SlideFrame.At child h)
  have start := reset.seq ShortPage.clearFrame (ShortBank.frame room b h ready.1 size.1 lin.1)
  have old := (SlideCount.retain (ShortPage.clearFrame (fp := child) (h := h))
    (E := openingArea child) Finset.subset_union_left (fun _ _ _ _ out => out)).seq
    (SlideCount.retain (b.run child high h ready.1) Finset.subset_union_right (fun _ _ _ _ out => out))
  exact (start.seq old (ShortBank.frame room A _ ready.2 size.2 lin.2)).weaken
    (fun _ hu => (SlidePort.readEntry a .shortVia high hu).1)

def basicSuffix (t : Text) : Text :=
  seqs (projectTexts++[ChildText.ask t 0 5 20 21,meterText]++headTexts)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
