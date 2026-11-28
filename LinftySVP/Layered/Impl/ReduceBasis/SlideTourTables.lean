import LinftySVP.Layered.Impl.ReduceBasis.SlideGramCaller
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

structure Tables (m d : ℕ) where
  fp : ℕ
  bp : ℕ
  dst : ℕ
  p : ℕ
  high : 257<fp
  frameEnd : fp+96 ≤ p
  basisRoom : Buffer fp p bp (2*(m*d))
  resultRoom : Buffer fp p dst (2*(d*d))

def Tables.q {m d} (l : Tables m d) := l.p+2*(d*d)
def Tables.x {m d} (l : Tables m d) := l.q+2*(d*d)
def Tables.y {m d} (l : Tables m d) := l.x+2*(m*d)
def Tables.left {m d} (l : Tables m d) := l.y+2*(m*d)
def Tables.right {m d} (l : Tables m d) := l.left+2*d
def Tables.work {m d} (l : Tables m d) := l.right+2*d

macro "tour_layout" l:ident : tactic => `(tactic|
  (have := Tables.high $l
   have := Tables.frameEnd $l
   obtain ⟨⟨bh,bf⟩,be⟩ := Tables.basisRoom $l
   obtain ⟨⟨dh,df⟩,de⟩ := Tables.resultRoom $l
   try simp only [Tables.work,Tables.right,Tables.left,Tables.y,Tables.x,Tables.q,SlideCalls.frameWords,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false] at *
   omega))

def Tables.product {m d} (l : Tables m d) (second : Bool) : MatrixRoom m d where
  fp := l.fp
  b := l.bp
  u := if second then l.q else l.p
  out := if second then l.y else l.x
  p := l.work
  high := l.high
  frameEnd := by tour_layout l
  basisFrame := l.basisRoom.toApart
  changeFrame := by cases second <;> exact ⟨by tour_layout l,Or.inr (by tour_layout l)⟩
  outFrame := by cases second <;> exact ⟨by tour_layout l,Or.inr (by tour_layout l)⟩
  basisEnd := by tour_layout l
  changeEnd := by cases second <;> tour_layout l
  outEnd := by cases second <;> tour_layout l

def header {m d} (l : Tables m d) (i : ℕ) :=
  [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 10 l.dst,field l.fp 11 l.work,
   field l.fp 18 i,field l.fp 19 l.p,field l.fp 20 l.q,field l.fp 21 l.x,field l.fp 22 l.y,
   field l.fp 23 l.left,field l.fp 24 l.right]

def flag {m d} (X Y : Mat m d) (i : ℕ) := decide (4*gsAt X i<gsAt Y i)

theorem normRead {m d} (X Y : Mat m d) (l : Tables m d) (i : ℕ) :
    PaidRule decision scratch
      [reg 170 l.left,reg 171 l.right,reg 172 i,reg 161 d,basis l.left (SlideGram.squareRow X),
        basis l.right (SlideGram.squareRow Y)] [reg 9 ((flag X Y i).toNat)] 21 := by
  apply SlideStraightCost.paid (ok := by rfl)
  apply (run X Y l.left l.right i).weaken
  · intro u h
    obtain ⟨left,right,idx,rank,x,y,_⟩ := h
    refine ⟨(scalar_holds ..).mp left,(scalar_holds ..).mp right,(scalar_holds ..).mp idx,
      (scalar_holds ..).mp rank,?_,?_,by tour_layout l,by tour_layout l⟩
    · intro j; simpa [SlideGram.squareRow] using (SlideWire.toPairs (SlideGram.squareRow X) l.left u x 0 j)
    · intro j; simpa [SlideGram.squareRow] using (SlideWire.toPairs (SlideGram.squareRow Y) l.right u y 0 j)
  · intro v h
    refine ⟨(scalar_holds ..).mpr ?_,trivial⟩
    change v 9=(if flag X Y i then 1 else 0) at h
    cases eq : flag X Y i <;> simpa [eq] using h

def chooseArea {m d} (l : Tables m d) := insert ctl (copyWrites l.fp l.dst (2*(d*d)))
def branchText : Text := .ifPos (9 : R) (SlideMatrices.copyMat 1 1 20 10) (SlideMatrices.copyMat 1 1 19 10)
def chooseInputs {m d} (l : Tables m d) (P Q : Change d) (tag : Bool) :=
  [reg 3 l.fp,reg 9 tag.toNat,field l.fp 1 d,field l.fp 10 l.dst,field l.fp 19 l.p,field l.fp 20 l.q,
    change l.p P,change l.q Q]

/-- Copy precisely the candidate chosen by the physical strict comparison.
The caller's output can be below the current frame. -/
theorem choosePaid {m d} (l : Tables m d) (P Q : Change d) (tag : Bool) :
    PaidRule branchText (chooseArea l) (chooseInputs l P Q tag) [change l.dst (if tag then Q else P)]
      (3+SlideFrameCopy.copyFee (2*(d*d))) := by
  have hp := l.high
  have hd := l.resultRoom.high
  have ctrl : ctl∈chooseArea l := Finset.mem_insert_self ..
  have sub : copyWrites l.fp l.dst (2*(d*d)) ⊆ chooseArea l := Finset.subset_insert ..
  have path (yes : Bool) :
      let src := if yes then l.q else l.p
      let slot := if yes then 20 else 19
      let U := if yes then Q else P
      PaidRule (SlideMatrices.copyMat 1 1 slot 10) (chooseArea l) (chooseInputs l P Q tag)
        [change l.dst U] (SlideFrameCopy.copyFee (2*(d*d))) := by
    intro src slot U
    have s0 : 257<src := by cases yes <;> dsimp [src] <;> tour_layout l
    have sep : l.dst ≤ src := by cases yes <;> dsimp [src] <;> tour_layout l
    have past : l.fp+48<src := by cases yes <;> dsimp [src] <;> tour_layout l
    apply SlideInstall.keepPaid (paidCopyPlane (SlideWire.changeGrid U) l.fp 1 1 slot 10 src l.dst hp s0 hd
      (Or.inr past) (by cases yes <;> decide) (by decide) (Or.inl sep)) sub
    · intro u h; apply Journal.read (j := Journal.entry (chooseInputs l P Q tag)) (fun _ hit => known_of_mem h hit)
      cases yes <;> dsimp [slot,src,U] <;> slide_read_sources
    · exact fun _ _ _ _ h => h
  cases tag with
  | false =>
    apply Paid.no (r := 9) (x := 0) (by decide) (fun _ h => (scalar_holds 9 _ _).mp h.2.1) ctrl _ (path false)
    intro u h
    exact ⟨fun i => (show (u.update ctl 1) (l.dst+i.val)=u (l.dst+i.val) by
      simp [Finsupp.update_apply,show ctl=256 from rfl]; omega).trans (h.1 i),trivial⟩
  | true =>
    apply (Paid.yes (r := 9) (b := SlideMatrices.copyMat 1 1 19 10) (x := 1) (by decide) (fun _ (h : SlideMemory.Known (chooseInputs l P Q true) _) =>
      (scalar_holds 9 _ _).mp h.2.1) (path true)).widen (fun _ h => h) (fun _ h => h)
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
