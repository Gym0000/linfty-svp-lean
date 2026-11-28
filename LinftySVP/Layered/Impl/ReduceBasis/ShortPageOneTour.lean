import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourInvoke
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideOneTour
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)
open SlideInner (loopFp loopWork)

theorem keepWindow {w t D E P Q P' Q' fee} (h : Top.PFrag w t D P Q fee) (inc : D ⊆ E)
    (pre : ∀ u, P' u → P u) (post : ∀ u v, P' u → SameOutside D u v → Q v → Q' v) :
    Top.PFrag w t E P' Q' fee := h.weaken pre post inc le_rfl

theorem widenWindow {w t D P Q P' Q' fee fee'} (h : Top.PFrag w t D P Q fee)
    (pre : ∀ u, P' u → P u) (post : ∀ v, Q v → Q' v) (le : fee ≤ fee') :
    Top.PFrag w t D P' Q' fee' := h.weaken pre (fun _ v _ _ => post v) (fun _ => id) le

theorem invokeTourP (w : Window) {m d k total} (o : Oracle) (t : Text) (l : Layout m d k total) (B : Mat m d)
    (fuel n : ℕ) (U : Change d) (s : Ledger) (tag : Bool) (top cost : ℕ) (space : moveFp l+96 ≤ top)
    (room : loopWork l+96<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hk : k<w.hi)
    (fuelWord : n.size ≤ (w.env 0).width)
    (bill : (s.ops+(C5.tour o B k U).localOps).size ≤ (w.env 0).width)
    (peak : (max s.peak (C5.tour o B k U).peak).size ≤ (w.env 0).width)
    (hit : SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total)
    (child : let r := C5.tour o B k U
      Top.PFrag w t (SlideTourFrame.area l top) (SlideShort.WithHistory l (SlideTourFrame.inputs l B U s.calls) s.calls)
        (SlideShort.WithHistory l (SlideTourFrame.output l s.calls r) (s.calls++r.calls)) cost) :
    let r := C5.tour o B k U
    Top.PFrag w (SlideCalls.invoke t bindings true) (SlideInner.loopArea l top)
      (SlideShort.WithHistory l (SlideOneTour.staged l B fuel n U s tag) s.calls)
      (SlideShort.WithHistory l (returned l B fuel n s r) (s.calls++r.calls)) (85+cost+65) := by
  intro r
  let fp := loopFp l
  let cp := loopWork l
  let qs := s.calls++r.calls
  let xs := wires l s.calls
  let x := low n tag
  let y : Report := ⟨r.localOps,r.peak,l.desc+5*qs.length,l.data+SlidePort.wordsUsed qs,qs.length,r.out.1.toNat⟩
  let D := SlideTourFrame.area l top
  let P (u : Memory) := SlideMemory.Known [basis l.bp B,change l.up U] u ∧ SlideDurable.Packed u s.calls l.desc l.data
  let Q (u : Memory) := (change l.up r.out.2).Holds u ∧ SlideDurable.Packed u qs l.desc l.data
  have old := hit.left
  have n0 := old.count; have z0 := old.data
  have n1 : qs.length ≤ total.length := hit.count
  have z1 : SlidePort.wordsUsed qs ≤ SlidePort.wordsUsed total := hit.data
  have keepP {u v : Memory} (fr : SameOutside (prepArea cp) u v) (h : P u) : P v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; constructor <;> apply park_plane <;> intro _ _ _
      all_goals dsimp only [cp] at *; one_tour_bounds l
    · intro j hi; dsimp only [cp] at *; one_tour_bounds l
  have safe : Safe D (savedCaller fp cp s.ops s.peak x) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; dsimp only [D,cp,fp] at *; one_tour_bounds l
  have keepQ {u v : Memory} (fr : SameOutside (resumeArea fp) u v) (h : Q u) : Q v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change l.up+i.val∉_; have hi := i.isLt; change i.val<2*(d*d) at hi; dsimp only [fp]; one_tour_bounds l
    · intro i hi; dsimp only [fp] at *; one_tour_bounds l
  let src := [reg 3 cp,field cp 11 (cp+96),field cp 0 m,field cp 1 d,field cp 2 l.bp,field cp 3 l.up,
    field cp 5 k,field cp 10 l.up,field cp 14 (l.desc+5*s.calls.length),field cp 15 (l.data+SlidePort.wordsUsed s.calls),
    field cp 16 s.calls.length]
  have body : Top.PFrag w t D (fun u => SlideMemory.Known (passed cp xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit cp y) u ∧ Q u) cost := by
    apply widenWindow child _ _ le_rfl
    · intro u h
      have data : SlideMemory.Known (src++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      exact ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem data hit) (by slide_read_sources),h.2.2⟩
    · intro u h
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit) (by slide_read_sources),?_,h.2⟩
      exact known_of_mem h.1 (by simp [SlideTourFrame.output,r])
  have bit (b : Bool) : b.toNat.size ≤ (w.env 0).width := by
    cases b
    · exact Nat.zero_le _
    · apply Top.abBelow (x := 1); tour_arena_bounds l
  have rwds : ReportFits w s.ops s.peak y := by
    refine ⟨bill,peak,?_,?_,?_,bit _⟩
    · apply Top.abBelow (x := l.desc+5*qs.length); tour_arena_bounds l
    · apply Top.abBelow (x := l.data+SlidePort.wordsUsed qs); tour_arena_bounds l
    · apply Top.abBelow (x := qs.length); tour_arena_bounds l
  have go := tourTransactionP w _ bindings xs true fp cp s.ops s.peak x y D cost P Q (by dsimp [fp]; tour_arena_bounds l)
    le_rfl room rfl (by
      intro v hv; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,3,5,10,14,15,16]:List ℕ).Nodup; decide) (by
      intro a ha; simp only [xs,wires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> tour_arena_bounds l)
    (⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,fuelWord,bit tag⟩) rwds keepP safe keepQ body
  apply keepWindow go (by intro j hi; dsimp only [D,fp,cp] at *; one_tour_bounds l)
  · intro u h
    let raw := [reg 3 fp,field fp 11 cp]++x.regs++[field fp 0 m,field fp 1 d,field fp 2 l.bp,
      field fp 10 l.up,field fp 5 k,field fp 10 l.up,field fp 14 (l.desc+5*s.calls.length),
      field fp 15 (l.data+SlidePort.wordsUsed s.calls),field fp 16 s.calls.length,field fp 12 s.ops,field fp 13 s.peak]
    have read : (Journal.entry (SlideOneTour.staged l B fuel n U s tag)).At u := fun _ hit => known_of_mem h.1 hit
    exact ⟨(show SlideMemory.Known raw u from Journal.read read (by slide_read_sources)),Journal.read read (by slide_read_sources),h.2⟩
  · intro u v h fr out
    have result := (known_append (callerExit fp s.ops s.peak true x y) [change l.up r.out.2] v).mpr ⟨out.1,out.2.1,trivial⟩
    have read := Journal.record (j := Journal.entry (SlideOneTour.staged l B fuel n U s tag)) (fun _ hit => known_of_mem h.1 hit) fr result
    refine ⟨Journal.read read ?_,out.2.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [D,fp,cp] at *; one_tour_bounds l

/-- The outer spill and reload use the same prepaid ledger and the same return
as the child. Both possible input tags save the current fuel. -/
theorem oneTourP {m d k total} (w : Window) (o : Oracle) (t : Text) (l : Layout m d k total) (B : Mat m d)
    (fuel n : ℕ) (U : Change d) (s : Ledger) (top cost : ℕ) (space : moveFp l+96 ≤ top)
    (room : loopWork l+96<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hk : k<w.hi)
    (fuelWord : n.size ≤ (w.env 0).width)
    (bill : (s.ops+(C5.tour o B k U).localOps).size ≤ (w.env 0).width)
    (peak : (max s.peak (C5.tour o B k U).peak).size ≤ (w.env 0).width)
    (hit : SlideArena.Prefix (s.calls++(C5.tour o B k U).calls) total)
    (child : let r := C5.tour o B k U
      Top.PFrag w (SlideVisitV2.tourText t) (SlideTourFrame.area l top)
        (SlideShort.WithHistory l (SlideTourFrame.inputs l B U s.calls) s.calls)
        (SlideShort.WithHistory l (SlideTourFrame.output l s.calls r) (s.calls++r.calls)) cost) :
    InstallWindow.Safety w (SlideVisitV2.oneTourText t) (SlideFuel.marked (SlideInner.view l B fuel top) U s n) := by
  let r := C5.tour o B k U
  let f := loopFp l
  have hf : 257<f := by dsimp [f]; tour_arena_bounds l
  have loc : f+12<w.hi := by dsimp [f]; tour_arena_bounds l
  intro u h
  obtain ⟨tag,flag⟩ : ∃ tag : Bool, u 9=(tag.toNat : ℤ) := h.2.elim (fun z => ⟨false,z⟩) (fun z => ⟨true,z⟩)
  have ws := (Nat.size_le_size (Nat.le_add_right s.ops r.localOps)).trans bill
  obtain ⟨v,i,store,_,fr,out⟩ := InstallWindow.storeWordP w f 12 s.ops 216 (by decide) hf loc ws u
    ⟨h.1.1.1.1,(scalar_holds ..).mpr h.1.2.1,trivial⟩
  have nc := hit.left.count
  have dc := hit.left.data
  let src := [reg 8 n,reg 9 tag.toNat]++SlideInner.payloadWords l B fuel U s.calls s.peak
  have before : Known src u := (known_append _ _ _).mpr
    ⟨⟨(scalar_holds ..).mpr h.1.2.2,(scalar_holds ..).mpr flag,trivial⟩,h.1.1.1⟩
  have atCall : SlideShort.WithHistory l (SlideOneTour.staged l B fuel n U s tag) s.calls v := by
    refine ⟨Journal.read (Journal.record (j := Journal.entry src) (fun _ mem => known_of_mem before mem) fr out) ?_,SlideDurable.keep fr ?_ h.1.1.2⟩
    · slide_read_sources
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals dsimp only [f] at *; one_tour_bounds l
    · intro j hj; dsimp only [f] at *; one_tour_bounds l
  obtain ⟨z,j,mid,_,_,res⟩ := invokeTourP w o _ l B fuel n U s tag top cost space room hm hd hk
    fuelWord bill peak hit child v atCall
  have arg : Known [reg 3 f,field f 12 (s.ops+r.localOps)] z :=
    Journal.read (j := Journal.entry (returned l B fuel n s r)) (fun _ mem => known_of_mem res.1 mem) (by slide_read_sources)
  obtain ⟨last,h',ld,_,_,_⟩ := InstallWindow.loadWordP w f 12 (s.ops+r.localOps) 216 hf loc bill z arg
  exact ⟨last,i+(j+(h'+0)),store.seq (mid.seq (ld.seq (Steps.skip w last)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
