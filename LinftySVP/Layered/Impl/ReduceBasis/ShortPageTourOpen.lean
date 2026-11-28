import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourVisits

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideFrame (Action Bin)

private theorem allocatedStart (w : Window) (fp : ℕ) (xs : List (ℕ × ℕ)) (act : Action) (hf : 257<fp)
    (room : fp+41<w.hi) (slots : ∀ x∈xs, x.1<12) (ready : act.ready (SlideFrame.table xs))
    (fit : InstallWindow.ActionFits fp w.hi act (SlideFrame.table xs)) :
    InstallWindow.Safety w (.seq SlideCalls.enterNested act.text) (Known (reg 3 fp::SlideFrame.memoryFields fp xs)) := by
  intro u h
  obtain ⟨v,i,go,_,fr,out⟩ := nestedStartP w fp hf room u ⟨h.1,trivial⟩
  have kept : Known (SlideFrame.memoryFields fp xs) v := by
    apply transport _ fr h.2
    intro y hy
    obtain ⟨x,hit,rfl⟩ := List.mem_map.mp hy
    have := slots x hit
    apply (park_scalar ..).mpr
    simp [SlideNested.startArea]; omega
  obtain ⟨z,j,alloc,_⟩ := InstallWindow.action w fp hf act _ ready fit v
    ⟨(scalar_holds ..).mp out.1,hf,SlideFrame.readTable xs kept⟩
  exact ⟨z,i+j,go.seq alloc⟩

theorem tourOpenP {m d k hist} (w : Window) (l : SlideShort.Layout m d k hist) (B : Mat m d) (U : Change d) (past : List Query) (hit : SlideArena.Prefix past hist)
    (room : (SlideArena.tables l).work<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hk : k<w.hi) :
    Top.PFrag w (seqs (SlideCalls.enterNested::SlideTourFrame.allocs.map Action.text))
      (SlideTourFrame.openArea l) (SlideShort.WithHistory l (SlideTourFrame.inputs l B U past) past)
      (SlideShort.WithHistory l (SlideTourFrame.initial l B U past) past) 200 := by
  apply recoverPaid (SlideTourFrame.opening l B U past hit)
  intro u hu
  refine allocatedStart w (SlideArena.tables l).fp (SlideTourFrame.source l) SlideTourFrame.plan (SlideArena.tables l).high (by tour_arena_bounds l) ?_ ?_ ?_ u ?_
  · intro y hy; simp only [SlideTourFrame.source,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> norm_num
  · simp [SlideTourFrame.plan,SlideTourFrame.allocs,SlideTourFrame.pair,SlideFrame.actions,SlideFrame.matrix,SlideFrame.allocate,
      Action.ready,Action.eval,SlideFrame.present,SlideFrame.number,SlideFrame.table,SlideTourFrame.source,Put,Bin.natValue,
      SlideCalls.frameWords]
    (repeat' apply And.intro) <;> positivity
  · simp [InstallWindow.ActionFits,SlideTourFrame.plan,SlideTourFrame.allocs,SlideTourFrame.pair,SlideFrame.actions,SlideFrame.matrix,
      SlideFrame.allocate,Action.eval,SlideFrame.number,SlideFrame.table,SlideTourFrame.source,Put,Bin.natValue]
    (repeat' apply And.intro) <;> tour_arena_bounds l
  · change Known [reg 3 (SlideArena.tables l).fp, field (SlideArena.tables l).fp 0 m, field (SlideArena.tables l).fp 1 d, field (SlideArena.tables l).fp 5 k, field (SlideArena.tables l).fp 11 (SlideArena.tables l).p] u
    apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem hu.1 hit)
    slide_read_sources

theorem moveOpenP {m d r hist} (w : Window) (l : SlideMove.Layout m d r hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool)
    (room : l.work<w.hi) (hm : m<w.hi) (hd : d<w.hi) (hr : r<w.hi) :
    Top.PFrag w (seqs (SlideCalls.enterNested::SlideMove.allocs.map Action.text))
      (SlideMove.startArea l) (SlideMove.entry l B U i dual)
      (fun v => Known (SlideMove.initial l B U i dual) v ∧ SlideDurable.Packed v hist l.desc l.data) 134 := by
  apply recoverPaid (SlideMove.openFrame l B U i dual)
  intro u hu
  refine allocatedStart w l.fp (SlideMove.source l) SlideMove.plan (by move_layout l) (by move_layout l) ?_ ?_ ?_ u ?_
  · intro y hy; simp only [SlideMove.source,List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> norm_num
  · simp [SlideMove.plan,SlideMove.allocs,SlideFrame.actions,SlideFrame.matrix,SlideFrame.allocate,
      Action.ready,Action.eval,SlideFrame.present,SlideFrame.number,SlideFrame.table,SlideMove.source,Put,Bin.natValue,
      SlideCalls.frameWords]
    (repeat' apply And.intro) <;> positivity
  · simp [InstallWindow.ActionFits,SlideMove.plan,SlideMove.allocs,SlideFrame.actions,SlideFrame.matrix,
      SlideFrame.allocate,Action.eval,SlideFrame.number,SlideFrame.table,SlideMove.source,Put,Bin.natValue]
    (repeat' apply And.intro) <;> move_layout l
  · change Known [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 7 r,field l.fp 11 l.cp] u
    apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem hu.1 hit)
    slide_read_sources

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
