import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideTourFrame
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

theorem invokeSweepP {m d k total} (w : Window) (o : Oracle) (t : Text) (l : Layout m d k total)
    (B : Mat m d) (U : Change d) (past : List Query) (top cost : ℕ)
    (visit : SlideArena.Prefix (past++(C5.primalSweep o B k U).calls) total)
    (room : sweepFp l+96<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hk : k<w.hi)
    (bill : (C5.primalSweep o B k U).localOps.size ≤ (w.env 0).width)
    (peak : (C5.primalSweep o B k U).peak.size ≤ (w.env 0).width)
    (body : let r := C5.primalSweep o B k U
      Top.PFrag w t (SlideSweepFrame.area l top)
        (SlideShort.WithHistory l (SlideSweepFrame.inputs l B U past) past)
        (SlideShort.WithHistory l (SlideSweepFrame.exitWords l past r) (past++r.calls)) cost) :
    let r := C5.primalSweep o B k U
    Top.PFrag w (SlideCalls.invoke t sweepArgs) (sweepArea l top) (SlideShort.WithHistory l (initial l B U past) past)
      (SlideShort.WithHistory l (afterSweep l B past r) (past++r.calls)) (85+cost+63) := by
  intro r
  let f := (tables l).fp
  let c := sweepFp l
  let xs := sweepWires l past
  let D := SlideSweepFrame.area l top
  let qs := past++r.calls
  let y : Report := ⟨r.localOps,r.peak,l.desc+5*qs.length,l.data+SlidePort.wordsUsed qs,qs.length,0⟩
  let P (u : Memory) := SlideMemory.Known [basis l.bp B,change l.up U] u ∧ SlideDurable.Packed u past l.desc l.data
  let Q (u : Memory) := (change (tables l).p r.out).Holds u ∧ SlideDurable.Packed u qs l.desc l.data
  have h0 := visit.left
  have n0 := h0.count; have z0 := h0.data
  have n1 := visit.count; have z1 := visit.data
  change qs.length ≤ total.length at n1; change SlidePort.wordsUsed qs ≤ SlidePort.wordsUsed total at z1
  have keepP {u v : Memory} (fr : SameOutside (prepArea c) u v) (h : P u) : P v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; constructor <;> apply park_plane <;> intro _ _ _
      all_goals dsimp only [c] at *; tour_sweep_bounds l
    · intro j hi; dsimp only [c] at *; tour_sweep_bounds l
  have safe : Safe D (savedCaller f c 0 0 SlideShort.low) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr; dsimp only [D,f,c] at *; tour_sweep_bounds l
  have keepQ {u v : Memory} (fr : SameOutside (resumeArea f) u v) (h : Q u) : Q v := by
    refine ⟨fun i => (fr _ ?_).trans (h.1 i),SlideDurable.keep fr ?_ h.2⟩
    · change (tables l).p+i.val∉_; dsimp only [f] at *; tour_sweep_bounds l
    · intro j hi; dsimp only [f] at *; tour_sweep_bounds l
  let src := [reg 3 c,field c 11 (moveFp l),field c 0 m,field c 1 d,field c 2 l.bp,field c 3 l.up,
    field c 5 k,field c 10 (tables l).p,field c 14 (l.desc+5*past.length),field c 15 (l.data+SlidePort.wordsUsed past),field c 16 past.length]
  have callee : Top.PFrag w t D (fun u => SlideMemory.Known (passed c xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit c y) u ∧ Q u) cost := by
    apply widenWindow body _ _ le_rfl
    · intro u h
      have data : SlideMemory.Known (src++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      exact ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem data hit) (by slide_read_sources),h.2.2⟩
    · intro u h
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit) (by slide_read_sources),?_,h.2⟩
      exact known_of_mem h.1 (by simp [SlideSweepFrame.exitWords,r])
  have rwds : ReportFits w 0 0 y := by
    refine ⟨by simpa only [y,Nat.zero_add] using bill,by simpa only [y,Nat.zero_max] using peak,?_,?_,?_,Nat.zero_le _⟩
    · apply Top.abBelow (x := l.desc+5*qs.length); tour_arena_bounds l
    · apply Top.abBelow (x := l.data+SlidePort.wordsUsed qs); tour_arena_bounds l
    · apply Top.abBelow (x := qs.length); tour_arena_bounds l
  have go := tourTransactionP w _ sweepArgs xs false f c 0 0 SlideShort.low y D cost P Q (tables l).high
    (by dsimp [f,c]; tour_arena_bounds l) room rfl (by
      intro v hv; simp only [xs,sweepWires,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,3,5,10,14,15,16]:List ℕ).Nodup; decide) (by
      intro a ha; simp only [xs,sweepWires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> tour_arena_bounds l)
    (⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩) rwds keepP safe keepQ callee
  apply keepWindow go (fun _ h => h)
  · intro u h
    let raw := [reg 3 f,field f 11 c]++SlideShort.low.regs++[field f 0 m,field f 1 d,field f 2 l.bp,
      field f 3 l.up,field f 5 k,field f 19 (tables l).p,field f 14 (l.desc+5*past.length),
      field f 15 (l.data+SlidePort.wordsUsed past),field f 16 past.length,field f 12 0,field f 13 0]
    have ctx : (Journal.entry (initial l B U past)).At u := fun _ hx => known_of_mem h.1 hx
    exact ⟨(show SlideMemory.Known raw u from Journal.read ctx (by slide_read_sources)),Journal.read ctx (by slide_read_sources),h.2⟩
  · intro u v h fr out
    have data := (known_append (callerExit f 0 0 false SlideShort.low y) [change (tables l).p r.out] v).mpr ⟨out.1,out.2.1,trivial⟩
    simp only [callerExit,Report.parent,Nat.zero_add,Nat.zero_max] at data
    refine ⟨Journal.read (Journal.record (j := Journal.entry (initial l B U past)) (fun _ hit => known_of_mem h.1 hit) fr data) ?_,out.2.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [f,c,D] at *; tour_sweep_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
