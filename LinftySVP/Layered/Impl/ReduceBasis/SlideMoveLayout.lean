import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveRun

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideFrame (Action)

structure Layout (m d n : ℕ) (hist : List Query) where
  fp : ℕ
  bp : ℕ
  up : ℕ
  dst : ℕ
  desc : ℕ
  data : ℕ
  high : 257<desc
  descEnd : desc+5*(hist.length+1) ≤ data
  basisHigh : 257<bp
  logApart : bp+2*(m*d) ≤ desc ∨ data+SlidePort.wordsUsed hist+n+2*(m*n) ≤ bp
  logBeforeU : data+SlidePort.wordsUsed hist+n+2*(m*n) ≤ up
  logBeforeDst : data+SlidePort.wordsUsed hist+n+2*(m*n) ≤ dst
  basisEnd : bp+2*(m*d) ≤ fp
  changeEnd : up+2*(d*d) ≤ fp
  resultEnd : dst+2*(d*d) ≤ fp

def Layout.rp {m d n h} (l : Layout m d n h) := l.desc+5*h.length
def Layout.zp {m d n h} (l : Layout m d n h) := l.data+SlidePort.wordsUsed h
def Layout.cp {m d n h} (l : Layout m d n h) := l.fp+96
def Layout.ap {m d n h} (l : Layout m d n h) := l.cp+2*(m*d)
def Layout.vp {m d n h} (l : Layout m d n h) := l.ap+2*(m*n)
def Layout.wp {m d n h} (l : Layout m d n h) := l.vp+2*(n*n)
def Layout.work {m d n h} (l : Layout m d n h) := l.wp+2*(d*d)

macro "move_layout" l:ident : tactic => `(tactic|
  (have := Layout.high $l; have := Layout.descEnd $l; have := Layout.basisHigh $l; have := Layout.logApart $l
   have := Layout.logBeforeU $l; have := Layout.logBeforeDst $l; have := Layout.basisEnd $l
   have := Layout.changeEnd $l; have := Layout.resultEnd $l
   try simp only [Layout.work,Layout.wp,Layout.vp,Layout.ap,Layout.cp,Layout.rp,Layout.zp,SlideCalls.frameWords] at *
   omega))

def Layout.child {m d n h} (l : Layout m d n h) : SlidePrimal.Layout m n h where
  fp := l.work
  bp := l.ap
  dst := l.vp
  desc := l.desc
  data := l.data
  high := l.high
  descEnd := l.descEnd
  logBeforeB := by move_layout l
  logBeforeDst := by move_layout l
  basisEnd := by move_layout l
  resultEnd := by move_layout l

def Layout.product {m d n h} (l : Layout m d n h) : MatrixRoom m d where
  fp := l.fp
  b := l.bp
  u := l.up
  out := l.cp
  p := l.work
  high := by move_layout l
  frameEnd := by move_layout l
  basisFrame := ⟨l.basisHigh,Or.inl l.basisEnd⟩
  changeFrame := ⟨by move_layout l,Or.inl l.changeEnd⟩
  outFrame := ⟨by move_layout l,Or.inr (by move_layout l)⟩
  basisEnd := by move_layout l
  changeEnd := by move_layout l
  outEnd := by move_layout l

def allocs : List Action := [SlideFrame.matrix 18 0 1,SlideFrame.matrix 19 0 7,SlideFrame.matrix 20 7 7,SlideFrame.matrix 21 1 1]
def plan := SlideFrame.actions allocs
def source {m d n h} (l : Layout m d n h) : List (ℕ × ℕ) := [(0,m),(1,d),(7,n),(11,l.cp)]
def assigned {m d n h} (l : Layout m d n h) : List (ℕ × ℕ) :=
  [(0,m),(1,d),(7,n),(11,l.work),(18,l.cp),(19,l.ap),(20,l.vp),(21,l.wp)]
def offsets {m d n h} (l : Layout m d n h) :=
  [field l.fp 0 m,field l.fp 1 d,field l.fp 7 n,field l.fp 11 l.work,
   field l.fp 18 l.cp,field l.fp 19 l.ap,field l.fp 20 l.vp,field l.fp 21 l.wp]
def allocArea {m d n h} (l : Layout m d n h) := SlideDescriptors.bank ∪ {l.fp+11,l.fp+18,l.fp+19,l.fp+20,l.fp+21,l.fp+50}

theorem allocate {m d n h} (l : Layout m d n h) :
    PaidRule plan.text (allocArea l) [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 7 n,field l.fp 11 l.cp]
      (reg 3 l.fp::offsets l) 108 := by
  let s := SlideFrame.table (source l)
  have known : SlideInstall.Knows s {0,1,7,11} := by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> apply SlideFrame.present_nat
    · exact (rfl : s 0=some (m : ℤ))
    · exact (rfl : s 1=some (d : ℤ))
    · exact (rfl : s 7=some (n : ℤ))
    · exact (rfl : s 11=some (l.cp : ℤ))
  have valid := (SlideInstall.initialized plan _ s known (by decide)).1
  have given : ∀ a∈assigned l, plan.eval s a.1=some (a.2 : ℤ) := by
    intro a ha; simp only [assigned,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have run := plan.fields l.fp (by move_layout l) (source l) (assigned l) valid given
  have mask : SlideInstall.mask ∅ plan ⊆ ({11,18,19,20,21,50}:Finset ℕ) := by decide
  apply SlideStraightCost.paid (ok := by rfl)
  apply SlideCount.retain run _ (fun _ _ _ _ h => h)
  intro i hi
  rcases Finset.mem_union.mp hi with mem|mem
  · exact Finset.mem_union_left _ (by simp [SlideFrame.regs,show ctl=256 from rfl,SlideDescriptors.bank] at *; omega)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have ix := mask hj; simp [allocArea] at ix ⊢; omega

def permanent {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (start : ℕ) (dual : Bool) :=
  [field l.fp 2 l.bp,field l.fp 3 l.up,field l.fp 6 start,field l.fp 8 dual.toNat,field l.fp 10 l.dst,
   basis l.bp B,change l.up U]
def entry {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) (u : Memory) :=
  SlideMemory.Known ([reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 7 n,field l.fp 11 l.cp,field l.fp 14 l.rp,
    field l.fp 15 l.zp,field l.fp 16 hist.length]++permanent l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data
def fixed {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :=
  offsets l++(field l.fp 17 0::permanent l B U i dual)
def initial {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :=
  [reg 3 l.fp,field l.fp 12 0,field l.fp 13 0,field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 hist.length]++
    fixed l B U i dual++SlideShort.low.regs
def startArea {m d n hist} (l : Layout m d n hist) := SlideNested.startArea l.fp ∪ allocArea l

macro "move_open_bounds" l:ident : tactic => `(tactic|
  (try simp only [startArea,SlideNested.startArea,allocArea,SlideDurable.words,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   move_layout $l))

theorem openFrame {m d n hist} (l : Layout m d n hist) (B : Mat m d) (U : Change d) (i : ℕ) (dual : Bool) :
    Paid (seqs (SlideCalls.enterNested::allocs.map Action.text)) (startArea l) (entry l B U i dual)
      (fun v => SlideMemory.Known (initial l B U i dual) v ∧ SlideDurable.Packed v hist l.desc l.data) 134 := by
  let S := [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 7 n,field l.fp 11 l.cp,field l.fp 14 l.rp,
    field l.fp 15 l.zp,field l.fp 16 hist.length]++permanent l B U i dual
  let H := SlideNested.initialized l.fp++S
  let P (u : Memory) := SlideMemory.Known H u ∧ SlideDurable.Packed u hist l.desc l.data
  have reset : Paid SlideCalls.enterNested (startArea l) (entry l B U i dual) P 26 := by
    apply SlideInstall.keepPaid (SlideNested.enter l.fp (by move_layout l)) Finset.subset_union_left (fun _ h => ⟨h.1.1,trivial⟩)
    intro u v h fr out
    refine ⟨(known_append _ _ _).mpr ⟨out,transport ?_ fr h.1⟩,SlideDurable.keep fr (by intro j hj; move_open_bounds l) h.2⟩
    simp only [S,permanent,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals move_open_bounds l
  apply Paid.seq (d := 108) reset
  apply SlideInstall.keepPaid (allocate l) Finset.subset_union_right
  · intro u h; apply Journal.read (j := Journal.entry H) (fun _ hit => known_of_mem h.1 hit); slide_read_sources
  · intro u v h fr out
    have written := Journal.record (j := Journal.entry H) (fun _ hit => known_of_mem h.1 hit) fr out
    refine ⟨Journal.read written ?_,SlideDurable.keep fr (by intro j hj; move_open_bounds l) h.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals move_open_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMove
