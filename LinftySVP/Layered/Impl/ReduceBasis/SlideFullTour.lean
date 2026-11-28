import LinftySVP.Layered.Impl.ReduceBasis.SlideTourDual

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def area {m d k total} (l : Layout m d k total) (top : ℕ) :=
  let f := (tables l).fp
  Finset.Ico 3 257 ∪ Finset.Ico l.desc (l.desc+5*total.length) ∪ Finset.Ico l.data l.zp ∪ Finset.Ico l.up l.cp ∪
    Finset.Ico f (f+80) ∪ Finset.Ico (f+87) top
def output {m d k total} (l : Layout m d k total) (past : List Query) (r : Run (Bool × Change d)) :=
  let a := tables l
  let qs := past++r.calls
  [reg 3 a.fp,field a.fp 12 r.localOps,field a.fp 13 r.peak,field a.fp 14 (l.desc+5*qs.length),
   field a.fp 15 (l.data+SlidePort.wordsUsed qs),field a.fp 16 qs.length,field a.fp 17 r.out.1.toNat,change l.up r.out.2]

theorem model {m d} (o : Oracle) (B : Mat m d) (k : ℕ) (U : Change d) :
    let p := C5.primalSweep o B k U
    let q := C5.moveAt o B p.out 1 (d-k) true
    let X := C5.applyChange B p.out
    let Y := C5.applyChange B q.out
    let b := SlideTour.flag X Y (d-k)
    let n := width X+width Y
    C5.tour o B k U=⟨(b,if b then q.out else p.out),p.localOps+q.localOps+arithmeticFee n,p.calls++q.calls,
      max (max p.peak q.peak) n⟩ := by
  intro p q X Y b n
  by_cases lt : 4*gsAt X (d-k)<gsAt Y (d-k)
  all_goals
    dsimp only [X,Y,q,p] at lt
    simp only [C5.applyChange_eq] at lt
    simp [C5.tour,C5.ArithmeticProof.matRead,Bind.bind,C5.arithmetic,Pure.pure,C5.paid,n,b,SlideTour.flag,X,Y,p,q,lt,Nat.add_assoc,max_assoc]

theorem itinerary {m d k total} (o : Oracle) (B : Mat m d) (U : Change d) (past : List Query)
    (hit : SlideArena.Prefix (past++(C5.tour o B k U).calls) total) :
    let p := C5.primalSweep o B k U
    let q := C5.moveAt o B p.out 1 (d-k) true
    SlideArena.Prefix ((past++p.calls)++q.calls) total := by
  rw [model] at hit; simpa only [List.append_assoc] using hit

theorem room {m d k total} (o : Oracle) (B : Mat m d) (U : Change d) (l : Layout m d k total) (past : List Query)
    (hit : SlideArena.Prefix (past++(C5.tour o B k U).calls) total) :
    SlideArena.OneRoom l (past++(C5.primalSweep o B k U).calls) (d-k) :=
  SlideArena.moveRoom o B (C5.primalSweep o B k U).out l (past++(C5.primalSweep o B k U).calls) 1 (d-k) true
    (itinerary o B U past hit)

macro "tour_whole_bounds" l:ident : tactic => `(tactic|
  (simp only [SlideTourFrame.area,SlideTourFrame.openArea,SlideTourFrame.allocArea,SlideNested.startArea,SlideTourFrame.sweepArea,SlideSweepFrame.area,SlideMove.region,
    SlideArena.moveLayout,SlideMove.Layout.rp,SlideMove.Layout.zp,SlideTour.candidateArea,SlideInvoke.prepArea,SlideInvoke.resumeArea,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Bool.true_eq,ite_true] at *
   tour_arena_bounds $l))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTourFrame
