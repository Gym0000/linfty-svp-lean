import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepFrame
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp moveLayout)

open SlideTourFrame

theorem dualMoveCallP {m d k total} (win : Window) (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d k total) (B : Mat m d)
    (past : List Query) (p : Run (Change d))
    (visit : SlideArena.Prefix ((past++p.calls)++(C5.moveAt o B p.out 1 (d-k) true).calls) total) :
    let q := C5.moveAt o B p.out 1 (d-k) true
    let old := past++p.calls
    let room := SlideArena.moveRoom o B p.out l old 1 (d-k) true visit
    let a := SlideArena.moveLayout l old (d-k) true room
    sweepFp l+96<win.hi → m<win.hi → d<win.hi →
    (p.localOps+q.localOps).size ≤ (win.env 0).width → (max p.peak q.peak).size ≤ (win.env 0).width →
    Top.PFrag win (SlideVisitV2.moveAtText s.code) (SlideMove.region a (SlideVisitV2.moveTop hi a true))
      (SlideMove.entry a B p.out 1 true) (SlideMove.returned a q) (SlideVisitV2.movePrice o a B p.out 1 true) →
    Top.PFrag win (SlideCalls.invoke (SlideVisitV2.moveAtText s.code) dualArgs) (dualAreaV2 hi l old room) (SlideShort.WithHistory l (afterSweep l B past p) old)
      (SlideShort.WithHistory l (beforeCompare l B past p q) (old++q.calls)) (97+SlideVisitV2.movePrice o a B p.out 1 true+63) := by
  intro q old room a endAt mw dw bill peak child
  let f := (tables l).fp
  let t := tables l
  have call := invokeMoveP win o s a B p.out 1 true child f 0 1 2 19 41 18 41 20 p.localOps p.peak SlideShort.low
    t.high (by change (tables l).fp+96 ≤ sweepFp l; tour_arena_bounds l)
    (by change l.data+SlidePort.wordsUsed old+(d-k)+2*(m*(d-k)) ≤ (tables l).fp
        have h := room.payload; tour_arena_bounds l)
    ⟨by change 257<(tables l).q; tour_arena_bounds l,Or.inr (by change (tables l).fp+96 ≤ (tables l).q; tour_arena_bounds l)⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    endAt mw dw (lt_of_le_of_lt (Nat.sub_le ..) dw) (by tour_arena_bounds l)
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ bill peak
  have one := SlideHistory.moveAt_calls o B p.out 1 (d-k) true
  change q.calls=_ at one
  have len : (old++q.calls).length=old.length+1 := by simp [one]
  have size : SlidePort.wordsUsed (old++q.calls)=SlidePort.wordsUsed old+(d-k)+2*(m*(d-k)) := by
    rw [SlideDurable.used_append,one]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.add_assoc,Nat.mul_assoc]
  have count := visit.count
  have words := visit.data
  change (old++q.calls).length ≤ total.length at count
  change SlidePort.wordsUsed (old++q.calls) ≤ SlidePort.wordsUsed total at words
  rw [len] at count; rw [size] at words
  apply keepWindow call (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (afterSweep l B past p)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    refine ⟨?_,out.2⟩
    let data := SlideTour.header t (d-k)++[basis l.bp B,change t.p p.out,change t.q q.out,
      field f 12 (p.localOps+q.localOps),field f 13 (max p.peak q.peak),field f 14 (l.desc+5*old.length+5),
      field f 15 (l.data+SlidePort.wordsUsed old+(d-k)+2*(m*(d-k))),field f 16 (old.length+1)]
    have all : SlideMemory.Known data v := by
      apply Journal.read (Journal.record (j := Journal.entry (afterSweep l B past p)) (fun _ hm => known_of_mem h.1 hm) fr out.1)
      slide_read_sources
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals try dsimp only [a,f,t] at *
      all_goals (try simp only [dualAreaV2] at *); tour_dual_bounds l
    change SlideMemory.Known (SlideTour.header t (d-k)++[basis l.bp B,change t.p p.out,change t.q q.out,
      field f 12 (p.localOps+q.localOps),field f 13 (max p.peak q.peak),field f 14 (l.desc+5*(old++q.calls).length),
      field f 15 (l.data+SlidePort.wordsUsed (old++q.calls)),field f 16 (old++q.calls).length]) v
    simpa only [len,size,data,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using all

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
