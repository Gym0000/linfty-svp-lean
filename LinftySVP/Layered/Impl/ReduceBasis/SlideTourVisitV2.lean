import LinftySVP.Layered.Impl.ReduceBasis.SlideTourChildrenV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

noncomputable def numericFeeV2 {m d k total} (o : Oracle) (B : Mat m d) (U : Change d) (l : Layout m d k total)
    (past : List Query) (hit : SlideArena.Prefix (past++(C5.tour o B k U).calls) total) :=
  let p := C5.primalSweep o B k U
  let q := C5.moveAt o B p.out 1 (d-k) true
  let a := SlideArena.moveLayout l (past++p.calls) (d-k) true (room o B U l past hit)
  SlideVisitV2.movePrice o a B p.out 1 true+SlideTour.candidateFee (tables l) B p.out q.out

theorem fromSweepV2 {m d k total} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈total, SlideVisitV2.Visit s hi q.basis) (l : Layout m d k total) (B : Mat m d)
    (U : Change d) (past : List Query) (top cost : ℕ) (cap : SlideVisitV2.Bound l hi top)
    (hit : SlideArena.Prefix (past++(C5.tour o B k U).calls) total)
    (body : let p := C5.primalSweep o B k U
      Paid (SlideVisitV2.primalSweepText s.code) (SlideSweepFrame.area l top)
        (SlideShort.WithHistory l (SlideSweepFrame.inputs l B U past) past)
        (SlideShort.WithHistory l (SlideSweepFrame.exitWords l past p) (past++p.calls)) cost) :
    let r := C5.tour o B k U
    Paid (SlideVisitV2.tourText s.code) (area l top) (SlideShort.WithHistory l (inputs l B U past) past)
      (SlideShort.WithHistory l (output l past r) (past++r.calls)) (508+cost+numericFeeV2 o B U l past hit) := by
  intro r
  let p := C5.primalSweep o B k U
  let q := C5.moveAt o B p.out 1 (d-k) true
  let a := tables l
  let w := width (C5.applyChange B p.out)+width (C5.applyChange B q.out)
  let flag := SlideTour.flag (C5.applyChange B p.out) (C5.applyChange B q.out) (d-k)
  let old := past++p.calls
  let qs := old++q.calls
  have ix := itinerary o B U past hit
  have room := room o B U l past hit
  let sub := SlideArena.moveLayout l old (d-k) true room
  have cs := cap.frames; have cn := cap.numeric
  have ch : SlideVisitV2.moveTop hi sub true ≤ top := cap.paysArea old (d-k) (Nat.sub_le ..) true room
  have len : qs.length ≤ total.length := ix.count
  have dat : SlidePort.wordsUsed qs ≤ SlidePort.wordsUsed total := ix.data
  have one := SlideHistory.moveAt_calls o B p.out 1 (d-k) true
  have n : old.length+1 ≤ total.length := by simpa [qs,q,one] using len
  have z : SlidePort.wordsUsed old+(d-k)+2*(m*(d-k)) ≤ SlidePort.wordsUsed total := by
    simpa [qs,q,one,SlideDurable.used_append,SlidePort.wordsUsed,SlideHistory.record,Nat.add_assoc,Nat.mul_assoc] using dat
  have start := SlideInstall.keepPaid (opening l B U past hit.left) (E := area l top)
    (by intro i hi; (try simp only [dualAreaV2] at *); tour_whole_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have first := SlideInstall.keepPaid (sweepText o (SlideVisitV2.primalSweepText s.code) l B U past top cost ix.left body) (E := area l top)
    (by intro i hi; (try simp only [dualAreaV2] at *); tour_whole_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have second := SlideInstall.keepPaid (dualV2 o s visits l B past p ix) (E := area l top)
    (by intro i hi; dsimp only [sub] at ch; dsimp only [old] at n z ch; (try simp only [dualAreaV2] at *); tour_whole_bounds l) (fun _ h => h) (fun _ _ _ _ h => h)
  have compare := SlideTour.candidates a B p.out q.out (d-k) (p.localOps+q.localOps) (max p.peak q.peak)
  have last : Paid (seqs SlideTour.bodyTexts) (area l top) (SlideShort.WithHistory l (beforeCompare l B past p q) qs)
      (SlideShort.WithHistory l (output l past r) (past++r.calls)) (SlideTour.candidateFee a B p.out q.out) := by
    apply SlideInstall.keepPaid compare (by intro i hi; dsimp only [a] at *; (try simp only [dualAreaV2] at *); tour_whole_bounds l)
    · intro u h; apply Journal.read (j := Journal.entry (beforeCompare l B past p q)) (fun _ mem => known_of_mem h.1 mem)
      slide_read_sources
    · intro u v h fr out
      have seen := Journal.record (j := Journal.entry (beforeCompare l B past p q)) (fun _ mem => known_of_mem h.1 mem) fr out
      have observed : SlideMemory.Known [reg 3 a.fp,field a.fp 12 (p.localOps+q.localOps+arithmeticFee w),
          field a.fp 13 (max (max p.peak q.peak) w),field a.fp 14 (l.desc+5*qs.length),
          field a.fp 15 (l.data+SlidePort.wordsUsed qs),field a.fp 16 qs.length,field a.fp 17 flag.toNat,
          change l.up (if flag then q.out else p.out)] v := by
        apply Journal.read seen
        slide_read_sources
        all_goals apply (park_scalar ..).mpr; dsimp only [a] at *; (try simp only [dualAreaV2] at *); tour_whole_bounds l
      have logs : past++r.calls=qs := by change past++(C5.tour o B k U).calls=qs; rw [model]; exact (List.append_assoc ..).symm
      refine ⟨?_,?_⟩
      · unfold output; rw [logs]
        change SlideMemory.Known [reg 3 a.fp,field a.fp 12 (C5.tour o B k U).localOps,field a.fp 13 (C5.tour o B k U).peak,
          field a.fp 14 (l.desc+5*qs.length),field a.fp 15 (l.data+SlidePort.wordsUsed qs),field a.fp 16 qs.length,
          field a.fp 17 (C5.tour o B k U).out.1.toNat,change l.up (C5.tour o B k U).out.2] v
        rw [model]; exact observed
      · rw [logs]; apply SlideDurable.keep fr _ h.2
        intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi
        dsimp only [a] at *; (try simp only [dualAreaV2] at *); tour_whole_bounds l
  have all := SlideLink.paid (SlideCalls.enterNested::allocs.map SlideFrame.Action.text) _ start (first.seq (second.seq last))
  exact all.widen (fun _ h => h) (fun _ h => h) (by
    change 200+(85+cost+63+((97+SlideVisitV2.movePrice o sub B p.out 1 true+63)+SlideTour.candidateFee a B p.out q.out)) ≤
      508+cost+(SlideVisitV2.movePrice o sub B p.out 1 true+SlideTour.candidateFee a B p.out q.out)
    omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
