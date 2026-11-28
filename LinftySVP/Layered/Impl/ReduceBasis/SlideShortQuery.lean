import LinftySVP.Layered.Impl.ReduceBasis.SlideShortProjection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def live {m d k qs} (l : Layout m d k qs) (x : Low) (B : Mat m d) (r : Run (Change d)) :=
  [reg 3 l.fp,field l.fp 12 r.localOps,field l.fp 13 r.peak,field l.fp 14 l.rp,
    field l.fp 15 l.zp,field l.fp 16 qs.length]++x.regs++sourceWords l B r.out

def planes {m d k qs} (l : Layout m d k qs) (o : Oracle) (B : Mat m d) :=
  [basis l.cp (transformed o B k),basis l.hp (projected o B k)]

def WithHistory {m d k qs} (l : Layout m d k qs) (xs : List Slice) (history : List Query) (u : Memory) :=
  Known xs u ∧ SlideDurable.Packed u history l.desc l.data

macro "short_safe" : tactic => `(tactic|
  (simp only [live,planes,sourceWords,fixedFields,Low.regs,List.cons_append,List.nil_append,
    safe_cons,safe_nil,and_true]
   repeat' apply And.intro))

theorem projectStage {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) (x : Low) :
    let r := C5.slide o B k
    Paid (seqs projectTexts) (projectArea l) (WithHistory l (live l x B r) r.calls)
      (WithHistory l (planes l o B++live l x B r) r.calls) (projectionCharge l B r.out) := by
  intro r
  apply SlideInstall.keepPaid (project l B r.out) (fun _ h => h)
  · intro u h
    apply Journal.read (j := Journal.entry (live l x B r)) (fun _ hit => known_of_mem h.1 hit)
    slide_read_sources
  · intro u v h fr out
    have safe : Safe (projectArea l) (live l x B r) := by
      short_safe
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals short_project_bounds l
    refine ⟨(known_append _ _ _).mpr ⟨out,transport safe fr h.1⟩,SlideDurable.keep fr ?_ h.2⟩
    intro i hi
    simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
    dsimp only [r] at hi
    short_project_bounds l

def afterAsk {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) (x : Low) :=
  let r := C5.slide o B k
  let H := projected o B k
  let q := C5.query o H
  SlideAsk.returned H (o H).out x l.fp l.rp l.zp (o H).work r.localOps r.peak q.localOps q.peak r.calls.length 21++
    (planes l o B++sourceWords l B r.out)


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
