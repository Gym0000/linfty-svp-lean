import LinftySVP.Layered.Impl.ReduceBasis.SlideSingleCall
import LinftySVP.Layered.Impl.ReduceBasis.SlideCombineCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlidePrimal (Layout)
open SlideFrame (Action)

def Dpos {m d qs} (l : Layout m d qs) := l.cp
def Upos {m d qs} (l : Layout m d qs) := Dpos l+2*(m*d)
def Vpos {m d qs} (l : Layout m d qs) := Upos l+2*(d*d)
def Cpos {m d qs} (l : Layout m d qs) := Vpos l+2*(d*d)
def Wpos {m d qs} (l : Layout m d qs) := Cpos l+2*(m*d)
def UVpos {m d qs} (l : Layout m d qs) := Wpos l+2*(d*d)
def work {m d qs} (l : Layout m d qs) := UVpos l+2*(d*d)

macro "dual_layout" l:ident : tactic => `(tactic|
  (try simp only [work,UVpos,Wpos,Cpos,Vpos,Upos,Dpos] at *
   primal_layout $l))

def child {m d qs} (l : Layout m d qs) : Layout m d qs where
  fp := work l
  bp := Dpos l
  dst := Upos l
  desc := l.desc
  data := l.data
  high := l.high
  descEnd := l.descEnd
  logBeforeB := by dual_layout l
  logBeforeDst := by dual_layout l
  basisEnd := by dual_layout l
  resultEnd := by dual_layout l

def product {m d qs} (l : Layout m d qs) : MatrixRoom m d where
  fp := l.fp
  b := l.bp
  u := Vpos l
  out := Cpos l
  p := work l
  high := by dual_layout l
  frameEnd := by dual_layout l
  basisFrame := ⟨by dual_layout l,Or.inl l.basisEnd⟩
  changeFrame := ⟨by dual_layout l,Or.inr (by dual_layout l)⟩
  outFrame := ⟨by dual_layout l,Or.inr (by dual_layout l)⟩
  basisEnd := by dual_layout l
  changeEnd := by dual_layout l
  outEnd := by dual_layout l

def allocs : List Action :=
  [SlideFrame.matrix 18 0 1,SlideFrame.matrix 19 1 1,SlideFrame.matrix 20 1 1,
   SlideFrame.matrix 21 0 1,SlideFrame.matrix 22 1 1,SlideFrame.matrix 23 1 1]
def plan := SlideFrame.actions allocs
def source {m d qs} (l : Layout m d qs) : List (ℕ × ℕ) := [(0,m),(1,d),(11,l.cp)]
def allocation {m d qs} (l : Layout m d qs) : List (ℕ × ℕ) :=
  [(0,m),(1,d),(11,work l),(18,Dpos l),(19,Upos l),(20,Vpos l),(21,Cpos l),(22,Wpos l),(23,UVpos l)]
def offsets {m d qs} (l : Layout m d qs) :=
  [field l.fp 0 m,field l.fp 1 d,field l.fp 11 (work l),field l.fp 18 (Dpos l),field l.fp 19 (Upos l),
   field l.fp 20 (Vpos l),field l.fp 21 (Cpos l),field l.fp 22 (Wpos l),field l.fp 23 (UVpos l)]

def allocArea {m d qs} (l : Layout m d qs) := SlideDescriptors.bank ∪ {l.fp+11,l.fp+18,l.fp+19,l.fp+20,l.fp+21,l.fp+22,l.fp+23,l.fp+50}

theorem allocate {m d qs} (l : Layout m d qs) :
    PaidRule plan.text (allocArea l) [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 11 l.cp]
      (reg 3 l.fp::offsets l) 162 := by
  let h := SlideFrame.table (source l)
  have known : SlideInstall.Knows h {0,1,11} := by
    intro i hi; simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> apply SlideFrame.present_nat
    · exact (rfl : h 0=some (m : ℤ))
    · exact (rfl : h 1=some (d : ℤ))
    · exact (rfl : h 11=some (l.cp : ℤ))
  have ok := (SlideInstall.initialized plan _ h known (by decide)).1
  have reads : ∀ b∈allocation l, plan.eval h b.1=some (b.2 : ℤ) := by
    intro b h; simp only [allocation,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  let run := plan.fields l.fp (by primal_layout l) (source l) (allocation l) ok reads
  have mask : SlideInstall.mask ∅ plan ⊆ ({11,18,19,20,21,22,23,50} : Finset ℕ) := by decide
  apply SlideStraightCost.paid (ok := by rfl)
  apply SlideCount.retain run _ (fun _ _ _ _ h => h)
  intro i hi
  rcases Finset.mem_union.mp hi with mem|mem
  · exact Finset.mem_union_left _ (by simp [SlideFrame.regs,show ctl=256 from rfl,SlideDescriptors.bank] at *; omega)
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp mem
    have ix := mask hj
    simp [allocArea] at ix ⊢
    omega

def fixed {m d qs} (l : Layout m d qs) (B : Mat m d) :=
  offsets l++[field l.fp 2 l.bp,field l.fp 10 l.dst,field l.fp 17 0,basis l.bp B]
def initial {m d qs} (l : Layout m d qs) (B : Mat m d) :=
  [reg 3 l.fp,field l.fp 12 0,field l.fp 13 0,field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 qs.length]++
    fixed l B++SlideShort.low.regs
def startArea {m d qs} (l : Layout m d qs) := SlideNested.startArea l.fp ∪ allocArea l
def ready {m d qs} (l : Layout m d qs) (B : Mat m d) (u : Memory) :=
  SlideMemory.Known (initial l B) u ∧ SlideDurable.Packed u qs l.desc l.data

theorem openFrame {m d qs} (l : Layout m d qs) (B : Mat m d) :
    Paid (seqs (SlideCalls.enterNested::allocs.map Action.text)) (startArea l) (SlidePrimal.entry l B) (ready l B) 188 := by
  let P (u : Memory) := SlideMemory.Known (SlideNested.initialized l.fp++
    (field l.fp 14 l.rp::field l.fp 15 l.zp::field l.fp 16 qs.length::SlidePrimal.fixed l B)) u ∧ SlideDurable.Packed u qs l.desc l.data
  have start : Paid SlideCalls.enterNested (startArea l) (SlidePrimal.entry l B) P 26 := by
    apply SlideInstall.keepPaid (SlideNested.enter l.fp (by primal_layout l)) Finset.subset_union_left (fun _ h => ⟨h.1.1,trivial⟩)
    intro u v h fr out
    refine ⟨(known_append _ _ _).mpr ⟨out,transport ?_ fr h.1.2⟩,SlideDurable.keep fr (by intro j hi; primal_bounds l) h.2⟩
    simp only [SlidePrimal.fixed,safe_cons,safe_nil,and_true]; primal_safe l
  have placed : Paid plan.text (startArea l) P (ready l B) 162 := by
    apply SlideInstall.keepPaid (allocate l) Finset.subset_union_right
    · intro u h; apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit); slide_read_sources
    · intro u v h fr out
      have before := Journal.record (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit) fr out
      refine ⟨Journal.read before ?_,SlideDurable.keep fr ?_ h.2⟩
      · slide_read_sources
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals simp only [allocArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
          Finset.mem_Ico]; dual_layout l
      · intro j hi; simp only [allocArea,SlideDurable.words,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
          Finset.mem_singleton,Finset.mem_Ico] at *; dual_layout l
  exact start.seq placed

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
