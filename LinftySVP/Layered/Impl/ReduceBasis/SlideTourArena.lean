import LinftySVP.Layered.Impl.ReduceBasis.SlideMoveInvoke
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortTours
import LinftySVP.Layered.Impl.ReduceBasis.SlideTourCandidates

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArena
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

def Prefix (past whole : List Query) := ∃ rest, past++rest=whole

theorem Prefix.trans {a b c : List Query} (h : Prefix a b) (t : Prefix b c) : Prefix a c := by
  obtain ⟨x,rfl⟩ := h; obtain ⟨y,rfl⟩ := t; exact ⟨x++y,(List.append_assoc ..).symm⟩
theorem Prefix.front (a b : List Query) : Prefix a (a++b) := ⟨b,rfl⟩
theorem Prefix.left {a b c : List Query} (h : Prefix (a++b) c) : Prefix a c := (Prefix.front a b).trans h
theorem Prefix.count {a b : List Query} (h : Prefix a b) : a.length ≤ b.length := by obtain ⟨x,rfl⟩ := h; simp
theorem Prefix.data {a b : List Query} (h : Prefix a b) : SlidePort.wordsUsed a ≤ SlidePort.wordsUsed b := by
  obtain ⟨x,rfl⟩ := h; simp [SlideDurable.used_append]

def tables {m d k hist} (l : Layout m d k hist) : SlideTour.Tables m d where
  fp := SlideInner.loopWork l
  bp := l.bp
  dst := l.up
  p := SlideInner.loopWork l+96
  high := by dsimp [SlideInner.loopWork,SlideInner.loopFp]; short_layout l
  frameEnd := le_rfl
  basisRoom := ⟨⟨by short_layout l,Or.inl (by dsimp [SlideInner.loopWork,SlideInner.loopFp]; short_layout l)⟩,
    by dsimp [SlideInner.loopWork,SlideInner.loopFp]; short_layout l⟩
  resultRoom := ⟨⟨by short_layout l,Or.inl (by dsimp [SlideInner.loopWork,SlideInner.loopFp]; short_layout l)⟩,
    by dsimp [SlideInner.loopWork,SlideInner.loopFp]; short_layout l⟩

def sweepFp {m d k hist} (l : Layout m d k hist) := (tables l).work
def moveFp {m d k hist} (l : Layout m d k hist) := sweepFp l+96

macro "tour_arena_bounds" l:ident : tactic => `(tactic|
  (try simp only [moveFp,sweepFp,tables,SlideTour.Tables.work,SlideTour.Tables.right,SlideTour.Tables.left,
    SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,SlideInner.loopWork,SlideInner.loopFp,SlideCalls.frameWords] at *
   short_layout $l))

structure OneRoom {m d k hist} (l : Layout m d k hist) (past : List Query) (n : ℕ) : Prop where
  desc : l.desc+5*(past.length+1) ≤ l.data
  payload : l.data+SlidePort.wordsUsed past+n+2*(m*n) ≤ l.up

theorem room {m d k hist} (l : Layout m d k hist) (past : List Query) {n} {o : Oracle} {A : Mat m n}
    (visit : Prefix (past++[SlideHistory.record o A]) hist) : OneRoom l past n := by
  have a := visit.count
  have b := visit.data
  simp only [List.length_append,List.length_cons,List.length_nil] at a
  rw [SlideDurable.used_append] at b
  have amt : SlidePort.wordsUsed [SlideHistory.record o A]=n+2*(m*n) := by simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc]
  rw [amt] at b
  constructor <;> short_layout l

/-- A primal move writes the sweep output in place. The tour's dual move reads
that first candidate and writes the next plane. Both use a fresh child frame. -/
def moveLayout {m d k hist} (l : Layout m d k hist) (past : List Query) (n : ℕ) (direct : Bool)
    (room : OneRoom l past n) : SlideMove.Layout m d n past where
  fp := if direct then sweepFp l else moveFp l
  bp := l.bp
  up := (tables l).p
  dst := if direct then (tables l).q else (tables l).p
  desc := l.desc
  data := l.data
  high := by short_layout l
  descEnd := room.desc
  basisHigh := by short_layout l
  logApart := Or.inl (by short_layout l)
  logBeforeU := room.payload.trans (by tour_arena_bounds l)
  logBeforeDst := room.payload.trans (by cases direct <;> dsimp <;> tour_arena_bounds l)
  basisEnd := by cases direct <;> dsimp <;> tour_arena_bounds l
  changeEnd := by cases direct <;> dsimp <;> tour_arena_bounds l
  resultEnd := by cases direct <;> dsimp <;> tour_arena_bounds l

theorem moveRoom {m d k hist} (o : Oracle) (B : Mat m d) (U : Change d) (l : Layout m d k hist) (past : List Query)
    (i n : ℕ) (dual : Bool) (hit : Prefix (past++(C5.moveAt o B U i n dual).calls) hist) : OneRoom l past n := by
  rw [SlideHistory.moveAt_calls] at hit; exact room l past hit

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArena
