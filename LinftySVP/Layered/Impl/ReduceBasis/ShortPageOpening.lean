import LinftySVP.Layered.Impl.ReduceBasis.ShortPageActions
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (Action At Bin number)
open ArrayAudit (facts)
open private SlideShort.clearLow from LinftySVP.Layered.Impl.ReduceBasis.SlideShortOpening

theorem clear {T X fp : ℕ} {h : Store} (high : 257 < fp)
    (room : fp+96 ≤ T) :
    Access T X (Layered.block SlideShort.zeroOps) (At fp h) := by
  apply Access.block _ _ (by simp [SlideShort.zeroOps,Named.Op.lower])
  intro u _
  simp [SlideShort.zeroOps,blockBudget,atomBudget,Budget.join,Named.Op.lower,bank,
    Op.instruction,memoryAddresses,operands,show bits (0 : ℤ)=0 from rfl]
  omega

theorem clearFrame {fp : ℕ} {h : Store} :
    Fragment (Layered.block SlideShort.zeroOps) (Finset.Ico 4 10) (At fp h) (At fp h) := by
  have keep : ∀ {u v}, SameOutside (Finset.Ico 4 10) u v → At fp h u → At fp h v := by
    intro u v fr hu
    refine ⟨(fr 3 (by decide)).trans hu.pointer,hu.high,fun i z hz => ?_⟩
    exact (fr _ (by have := hu.high; simp; omega)).trans (hu.values i z hz)
  exact (SlideShort.clearLow.frame (At fp h) keep).weaken
    (fun _ hu => ⟨trivial,hu⟩) (fun _ hu => hu.2)

/-- The complete 107-instruction opening, with the actual allocation cursor
as its address bound and only address-size operands. -/
theorem openingAccess {m d T X : ℕ} (o : Oracle) (a : SlidePort.Args m d)
    (fp : ℕ) (high : 257 < fp) (hm : m ≤ T) (hd : d ≤ T) (hk : a.k ≤ T)
    (room : (SlideShort.canonical o a fp high).work+96 ≤ T) (addr : T.size ≤ X) :
    Access T X (seqs SlideShort.openingTexts)
      (Represents (facts (SlidePort.seed fp a .shortVia))) := by
  let l := SlideShort.canonical o a fp high
  let h := SlidePort.fields fp a .shortVia
  let b := SlideFrame.beginAction
  let A := SlideFrame.actions SlideShort.allocs
  have h0 : h 0=some (m : ℤ) := rfl
  have h1 : h 1=some (d : ℤ) := rfl
  have h5 : h 5=some (a.k : ℤ) := rfl
  have h11 : h 11=some (l.up : ℤ) := rfl
  have frame : fp+96 ≤ T := by
    have lo := l.basisStart
    have out := l.outputStart
    have desc := l.descStart
    have data := l.descEnd
    have up := l.dataEnd
    change l.work+96 ≤ T at room
    dsimp [SlideShort.Layout.work,SlideShort.Layout.hp,SlideShort.Layout.cp] at room
    change fp+96 ≤ l.bp at lo
    omega
  have ready : (Action.seq b A).ready h := by
    refine ⟨by simp [b,SlideFrame.beginAction,SlideFrame.actions,Action.ready,SlideCalls.frameWords],?_⟩
    refine (SlideInstall.initialized A ({0,1,5,11} : Finset ℕ) (b.eval h) ?_ (by decide)).1
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply SlideFrame.present_nat
    · exact (rfl : (b.eval h) 0=some (m : ℤ))
    · exact (rfl : (b.eval h) 1=some (d : ℤ))
    · exact (rfl : (b.eval h) 5=some (a.k : ℤ))
    · exact (rfl : (b.eval h) 11=some (l.up : ℤ))
  have bounds : ActionBound T (.seq b A) h := by
    have work : l.work=l.up+2*(d*d)+2*(m*d)+2*(m*a.k) := rfl
    change l.work+96 ≤ T at room
    simp [ActionBound,b,A,SlideFrame.beginAction,SlideShort.allocs,SlideFrame.actions,
      SlideFrame.matrix,SlideFrame.allocate,Action.eval,number,Put,Bin.natValue,h0,h1,h5,h11]
    repeat' apply And.intro <;> omega
  have run := (clear (h := h) high frame).seq clearFrame
    (action (.seq b A) h high frame addr ready bounds)
  have eq : Grid.Link.Equiv
      (.seq (Layered.block SlideShort.zeroOps) (.seq b.text A.text))
      (seqs SlideShort.openingTexts) := by
    intro pc
    simp [b,A,SlideShort.openingTexts,SlideShort.zeroOps,SlideCalls.enterNested,
      SlideCalls.beginCode,SlideFrame.beginAction,SlideFrame.actions,SlideShort.allocs,
      SlideFrame.matrix,SlideFrame.allocate,Action.text,
      seqs,SlideCalls.localOps,SlideCalls.peak,SlideCalls.changed,SlideCalls.zeroSlot,SlideCalls.oneSlot,
      Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc]
  exact (run.equiv eq).weaken (fun u hu => (SlidePort.readEntry a .shortVia high hu).1)

/-- Public specialization: the canonical history and three matrix planes
fit the original page for every reachable large suffix. -/
theorem opening_page {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let args := SlideOracleV2.shortArgs B (blockLength (a.n-j.val))
    Placements.RunsInPage a fp (seqs SlideShort.openingTexts)
      (Represents (facts (SlidePort.seed fp args .shortVia))) := by
  intro B args
  let T := fp+page a.n a.S
  have dim : a.n ≤ T := by
    have small := list_capacity a.n a.S
    have pos : 0 < 3^a.n := by positivity
    have mul := Nat.le_mul_of_pos_right (a.n+1) pos
    dsimp [T]; omega
  have hk := (block_range large).2.2
  have access := openingAccess (@exactMV) args fp high dim (by omega)
    (show blockLength (a.n-j.val) ≤ T by omega)
    (outer_in_page reachable j large fp high) (le_refl T.size)
  exact access.inPage le_rfl (by change T.size ≤ stdWidth a+T.size+2; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
