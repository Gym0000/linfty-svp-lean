import LinftySVP.Layered.Impl.ReduceBasis.SlideSweepVisitV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideFullTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

theorem sweepText {m d k total} (o : Oracle) (t : Text) (l : Layout m d k total)
    (B : Mat m d) (U : Change d) (past : List Query) (top cost : ℕ)
    (visit : SlideArena.Prefix (past++(C5.primalSweep o B k U).calls) total)
    (body : let r := C5.primalSweep o B k U
      Paid t (SlideSweepFrame.area l top)
        (SlideShort.WithHistory l (SlideSweepFrame.inputs l B U past) past)
        (SlideShort.WithHistory l (SlideSweepFrame.exitWords l past r) (past++r.calls)) cost) :
    let r := C5.primalSweep o B k U
    Paid (SlideCalls.invoke t sweepArgs) (sweepArea l top) (SlideShort.WithHistory l (initial l B U past) past)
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
  have callee : Paid t D (fun u => SlideMemory.Known (passed c xs) u ∧ P u)
      (fun u => SlideMemory.Known (childExit c y) u ∧ Q u) cost := by
    apply body.widen _ _ le_rfl
    · intro u h
      have data : SlideMemory.Known (src++[basis l.bp B,change l.up U]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      exact ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem data hit) (by slide_read_sources),h.2.2⟩
    · intro u h
      refine ⟨Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem h.1 hit) (by slide_read_sources),?_,h.2⟩
      exact known_of_mem h.1 (by simp [SlideSweepFrame.exitWords,r])
  have go := transaction _ sweepArgs xs false f c 0 0 SlideShort.low y D cost P Q (tables l).high
    (by dsimp [f,c]; tour_arena_bounds l) rfl (by
      intro v hv; simp only [xs,sweepWires,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,3,5,10,14,15,16]:List ℕ).Nodup; decide) keepP safe keepQ callee
  apply SlideInstall.keepPaid go (fun _ h => h)
  · intro u h
    let raw := [reg 3 f,field f 11 c]++SlideShort.low.regs++[field f 0 m,field f 1 d,field f 2 l.bp,
      field f 3 l.up,field f 5 k,field f 19 (tables l).p,field f 14 (l.desc+5*past.length),
      field f 15 (l.data+SlidePort.wordsUsed past),field f 16 past.length,field f 12 0,field f 13 0]
    have ctx : (Journal.entry (initial l B U past)).At u := fun _ hx => known_of_mem h.1 hx
    exact ⟨(show SlideMemory.Known raw u from Journal.read ctx (by slide_read_sources)),Journal.read ctx (by slide_read_sources),h.2⟩
  · intro u v h fr out
    have data := (known_append (callerExit f 0 0 false SlideShort.low y) [change (tables l).p r.out] v).mpr ⟨out.1,out.2.1,trivial⟩
    simp only [callerExit,Report.parent,Nat.zero_add,Nat.zero_max] at data
    have written := Journal.record (j := Journal.entry (initial l B U past)) (fun _ hit => known_of_mem h.1 hit) fr data
    refine ⟨Journal.read written ?_,out.2.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals dsimp only [f,c,D] at *; tour_sweep_bounds l

def dualAreaV2 {m d k total} (hi : ℕ → ℕ) (l : Layout m d k total)
    (past : List Query) (room : SlideArena.OneRoom l past (d-k)) :=
  let a := SlideArena.moveLayout l past (d-k) true room
  prepArea (sweepFp l) ∪ SlideMove.region a (SlideVisitV2.moveTop hi a true) ∪ resumeArea (tables l).fp

theorem dualV2 {m d k total} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈total, SlideVisitV2.Visit s hi q.basis) (l : Layout m d k total) (B : Mat m d)
    (past : List Query) (p : Run (Change d))
    (visit : SlideArena.Prefix ((past++p.calls)++(C5.moveAt o B p.out 1 (d-k) true).calls) total) :
    let q := C5.moveAt o B p.out 1 (d-k) true
    let old := past++p.calls
    let room := SlideArena.moveRoom o B p.out l old 1 (d-k) true visit
    let a := SlideArena.moveLayout l old (d-k) true room
    Paid (SlideCalls.invoke (SlideVisitV2.moveAtText s.code) dualArgs) (dualAreaV2 hi l old room) (SlideShort.WithHistory l (afterSweep l B past p) old)
      (SlideShort.WithHistory l (beforeCompare l B past p q) (old++q.calls)) (97+SlideVisitV2.movePrice o a B p.out 1 true+63) := by
  intro q old room a
  let f := (tables l).fp
  let t := tables l
  have call := SlideVisitV2.invokeMoveV2 o s a B p.out 1 true (SlideVisitV2.atMove visits B p.out true visit) f 0 1 2 19 41 18 41 20 p.localOps p.peak SlideShort.low
    t.high (by change (tables l).fp+96 ≤ sweepFp l; tour_arena_bounds l)
    (by change l.data+SlidePort.wordsUsed old+(d-k)+2*(m*(d-k)) ≤ (tables l).fp
        have h := room.payload; tour_arena_bounds l)
    ⟨by change 257<(tables l).q; tour_arena_bounds l,Or.inr (by change (tables l).fp+96 ≤ (tables l).q; tour_arena_bounds l)⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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
  apply SlideInstall.keepPaid call (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (afterSweep l B past p)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    have j := Journal.record (j := Journal.entry (afterSweep l B past p)) (fun _ hm => known_of_mem h.1 hm) fr out.1
    refine ⟨?_,out.2⟩
    let data := SlideTour.header t (d-k)++[basis l.bp B,change t.p p.out,change t.q q.out,
      field f 12 (p.localOps+q.localOps),field f 13 (max p.peak q.peak),field f 14 (l.desc+5*old.length+5),
      field f 15 (l.data+SlidePort.wordsUsed old+(d-k)+2*(m*(d-k))),field f 16 (old.length+1)]
    have all : SlideMemory.Known data v := by
      apply Journal.read j
      slide_read_sources
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals try dsimp only [a,f,t] at *
      all_goals (try simp only [dualAreaV2] at *); tour_dual_bounds l
    change SlideMemory.Known (SlideTour.header t (d-k)++[basis l.bp B,change t.p p.out,change t.q q.out,
      field f 12 (p.localOps+q.localOps),field f 13 (max p.peak q.peak),field f 14 (l.desc+5*(old++q.calls).length),
      field f 15 (l.data+SlidePort.wordsUsed (old++q.calls)),field f 16 (old++q.calls).length]) v
    simpa only [len,size,data,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using all

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
