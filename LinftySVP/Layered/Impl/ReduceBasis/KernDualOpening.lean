import LinftySVP.Layered.Impl.ReduceBasis.KernDualBefore
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageActions

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideDualMove
open SlideFrame (Action Bin number)

/-- All six allocations share the actual cursor. The products and both operands of
each increment fit; only the three named source fields must be initialized. -/
theorem allocateP {m d hist} (w : Window) (l : SlidePrimal.Layout m d hist)
    (top : work l ≤ w.hi) (mh : m≤w.hi) (dh : d≤w.hi) :
    Top.PRule w plan.text (allocArea l) [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 11 l.cp]
      (reg 3 l.fp::offsets l) 162 := by
  let h := SlideFrame.table (source l)
  have h0 : h 0=some (m : ℤ) := rfl
  have h1 : h 1=some (d : ℤ) := rfl
  have h11 : h 11=some (l.cp : ℤ) := rfl
  have knows : SlideInstall.Knows h {0,1,11} := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> apply SlideFrame.present_nat <;> assumption
  have ok := (SlideInstall.initialized plan _ h knows (by decide)).1
  have space : l.cp+2*(m*d)+2*(d*d)+2*(d*d)+2*(m*d)+2*(d*d)+2*(d*d) ≤ w.hi := top
  have bound : ShortPage.ActionBound w.hi plan h := by
    simp [ShortPage.ActionBound,plan,allocs,SlideFrame.actions,SlideFrame.matrix,SlideFrame.allocate,
      Action.eval,number,Put,Bin.natValue,h0,h1,h11]
    repeat' apply And.intro <;> omega
  have hf : 257<l.fp := by primal_layout l
  have go := ShortPage.action (X := (w.env 0).width) plan h hf (by dual_layout l) (Kern.window_bits w) ok bound
  apply Kern2.paidP (allocate l)
  intro u hu
  exact go w le_rfl le_rfl u ⟨(scalar_holds ..).mp hu.1,hf,SlideFrame.readTable (source l) hu.2⟩

theorem openP {m d hist} (w : Window) (l : SlidePrimal.Layout m d hist) (B : Mat m d)
    (top : work l ≤ w.hi) (mh : m≤w.hi) (dh : d≤w.hi) :
    Top.PFrag w (seqs (SlideCalls.enterNested::allocs.map Action.text)) (startArea l)
      (SlidePrimal.entry l B) (SlideDualMove.ready l B) 188 := by
  apply Kern2.paidP (openFrame l B)
  intro u h
  obtain ⟨v,k,st,_,fr,out⟩ := ShortPage.nestedStartP w l.fp (by dual_layout l) (by dual_layout l) u ⟨h.1.1,trivial⟩
  let src := [reg 3 l.fp,field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 hist.length]++SlidePrimal.fixed l B
  have mem := Journal.record (j := Journal.entry src) (fun _ hit => known_of_mem h.1 hit) fr out
  have fields : SlideMemory.Known [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 11 l.cp] v := by
    apply Journal.read mem
    slide_read_sources
    all_goals apply (park_scalar ..).mpr; simp [SlideNested.startArea]; dual_layout l
  obtain ⟨z,j,sz,_⟩ := allocateP w l top mh dh v fields
  exact ⟨z,_,st.seq sz⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
