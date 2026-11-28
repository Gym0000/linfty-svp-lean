import LinftySVP.Layered.Impl.ReduceBasis.SlideFullSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)
open SlideFrame (Action)

def pair (slot : ℕ) : Action := .seq (.binary .add 50 1 1) (SlideFrame.allocate slot 50)
def allocs : List Action := [.binary .sub 18 1 5,SlideFrame.matrix 19 1 1,SlideFrame.matrix 20 1 1,
  SlideFrame.matrix 21 0 1,SlideFrame.matrix 22 0 1,pair 23,pair 24]
def plan := SlideFrame.actions allocs
def source {m d k total} (l : Layout m d k total) : List (ℕ × ℕ) := [(0,m),(1,d),(5,k),(11,(tables l).p)]
def assigned {m d k total} (l : Layout m d k total) : List (ℕ × ℕ) :=
  let a := tables l
  [(0,m),(1,d),(5,k),(11,a.work),(18,d-k),(19,a.p),(20,a.q),(21,a.x),(22,a.y),(23,a.left),(24,a.right)]
def offsets {m d k total} (l : Layout m d k total) :=
  let a := tables l
  [field a.fp 0 m,field a.fp 1 d,field a.fp 5 k,field a.fp 11 a.work,field a.fp 18 (d-k),
   field a.fp 19 a.p,field a.fp 20 a.q,field a.fp 21 a.x,field a.fp 22 a.y,field a.fp 23 a.left,field a.fp 24 a.right]
def allocArea (fp : ℕ) := SlideDescriptors.bank ∪ {fp+11,fp+18,fp+19,fp+20,fp+21,fp+22,fp+23,fp+24,fp+50}

theorem allocate {m d k total} (l : Layout m d k total) :
    let a := tables l
    PaidRule plan.text (allocArea a.fp) [reg 3 a.fp,field a.fp 0 m,field a.fp 1 d,field a.fp 5 k,field a.fp 11 a.p]
      (reg 3 a.fp::offsets l) 174 := by
  intro a
  let s := SlideFrame.table (source l)
  have known : SlideInstall.Knows s {0,1,5,11} := by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply SlideFrame.present_nat
    · exact (rfl : s 0=some (m : ℤ))
    · exact (rfl : s 1=some (d : ℤ))
    · exact (rfl : s 5=some (k : ℤ))
    · exact (rfl : s 11=some (a.p : ℤ))
  have valid := (SlideInstall.initialized plan _ s known (by decide)).1
  have given : ∀ q∈assigned l, plan.eval s q.1=some (q.2 : ℤ) := by
    intro q h; simp only [assigned,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl |
      (simp only [SlideTour.Tables.work,SlideTour.Tables.right,Nat.two_mul d]; rfl)
  have raw := plan.fields a.fp a.high (source l) (assigned l) valid given
  have mask : SlideInstall.mask ∅ plan⊆({11,18,19,20,21,22,23,24,50}:Finset ℕ) := by decide
  apply SlideStraightCost.paid (ok := rfl)
  apply SlideCount.retain raw _ (fun _ _ _ _ h => h)
  intro i hi; rcases Finset.mem_union.mp hi with mem|mem
  · exact Finset.mem_union_left _ (by simp [SlideFrame.regs,show ctl=256 from rfl,SlideDescriptors.bank] at *; omega)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have ix := mask hj; simp [allocArea] at ix ⊢; omega

def inputs {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query) :=
  let a := tables l
  [reg 3 a.fp,field a.fp 0 m,field a.fp 1 d,field a.fp 2 l.bp,field a.fp 3 l.up,field a.fp 5 k,
   field a.fp 10 l.up,field a.fp 11 a.p,field a.fp 14 (l.desc+5*past.length),field a.fp 15 (l.data+SlidePort.wordsUsed past),
   field a.fp 16 past.length,basis l.bp B,change l.up U]
def fixed {m d k total} (l : Layout m d k total) (B : Mat m d) :=
  let f := (tables l).fp
  offsets l++[field f 2 l.bp,field f 3 l.up,field f 10 l.up,field f 41 1,basis l.bp B]
def initial {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query) :=
  let f := (tables l).fp
  [reg 3 f,field f 12 0,field f 13 0,field f 14 (l.desc+5*past.length),field f 15 (l.data+SlidePort.wordsUsed past),
   field f 16 past.length,change l.up U]++fixed l B++SlideShort.low.regs
def openArea {m d k total} (l : Layout m d k total) := SlideNested.startArea (tables l).fp ∪ allocArea (tables l).fp

macro "tour_open_bounds" l:ident : tactic => `(tactic|
  (try simp only [openArea,SlideNested.startArea,allocArea,SlideDurable.words,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   tour_arena_bounds $l))

theorem opening {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query)
    (h : SlideArena.Prefix past total) :
    Paid (seqs (SlideCalls.enterNested::allocs.map Action.text)) (openArea l)
      (SlideShort.WithHistory l (inputs l B U past) past) (SlideShort.WithHistory l (initial l B U past) past) 200 := by
  let f := (tables l).fp
  let S := inputs l B U past
  let H := SlideNested.initialized f++S
  let P := SlideShort.WithHistory l H past
  have nx := h.count
  have nz := h.data
  have set : Paid SlideCalls.enterNested (openArea l) (SlideShort.WithHistory l S past) P 26 := by
    apply SlideInstall.keepPaid (SlideNested.enter f (tables l).high) Finset.subset_union_left (fun _ h => ⟨h.1.1,trivial⟩)
    intro u v h fr out
    refine ⟨(known_append _ _ _).mpr ⟨out,transport ?_ fr h.1⟩,SlideDurable.keep fr ?_ h.2⟩
    · simp only [S,inputs,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals try dsimp only [f] at *
      all_goals tour_open_bounds l
    · intro j hj; dsimp only [f] at *; tour_open_bounds l
  apply Paid.seq (d := 174) set
  apply SlideInstall.keepPaid (allocate l) Finset.subset_union_right
  · intro u h; apply Journal.read (j := Journal.entry H) (fun _ hit => known_of_mem h.1 hit); slide_read_sources
  · intro u v h fr out
    have written := Journal.record (j := Journal.entry H) (fun _ hit => known_of_mem h.1 hit) fr out
    refine ⟨Journal.read written ?_,SlideDurable.keep fr (by intro j hj; tour_open_bounds l) h.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals try dsimp only [f] at *
    all_goals tour_open_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
