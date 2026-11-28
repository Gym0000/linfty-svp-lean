import LinftySVP.Layered.Impl.ReduceBasis.SlideTourArena

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp OneRoom)

def area {m d k total} (l : Layout m d k total) (top : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico l.desc (l.desc+5*total.length) ∪ Finset.Ico l.data l.zp ∪
    Finset.Ico (tables l).p (tables l).q ∪ Finset.Ico (sweepFp l) (sweepFp l+80) ∪ Finset.Ico (sweepFp l+87) top

def fixed {m d k total} (l : Layout m d k total) (B : Mat m d) :=
  let f := sweepFp l
  [reg 3 f,field f 0 m,field f 1 d,field f 2 l.bp,field f 3 l.up,field f 5 k,field f 10 (tables l).p,
   field f 11 (moveFp l),field f 17 0,field f 40 0,field f 41 1,basis l.bp B]
def payload {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (s : Ledger) :=
  let f := sweepFp l
  fixed l B++[reg 8 0,field f 12 s.ops,field f 13 s.peak,field f 14 (l.desc+5*s.calls.length),
    field f 15 (l.data+SlidePort.wordsUsed s.calls),field f 16 s.calls.length,change (tables l).p U]

macro "sweep_frame_bounds" l:ident : tactic => `(tactic|
  (try simp only [area,SlideSweep.controls,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,show ctl=256 from rfl] at *
   tour_arena_bounds $l))
macro "sweep_frame_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; sweep_frame_bounds $l)
    | (apply park_plane; intro _ _ _; sweep_frame_bounds $l)))

def view {m d k total} (l : Layout m d k total) (B : Mat m d) (top : ℕ) : SlideSweep.View d where
  area := area l top
  within := by intro i hi; sweep_frame_bounds l
  payload U s := SlideShort.WithHistory l (payload l B U s) s.calls
  stable := by
    intro U s u v fr h
    have safe : Safe SlideSweep.controls (payload l B U s) := by
      simp only [payload,fixed,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals sweep_frame_bounds l
    refine ⟨transport safe fr h.1,SlideDurable.keep fr ?_ h.2⟩
    intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hi; sweep_frame_bounds l

def low (d k i n : ℕ) : Low := ⟨d,k,i,n,0,0⟩
def putArgs := [SlideWorkspace.put 18 6,SlideWorkspace.put 19 7]
def staged {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (s : Ledger) (i n : ℕ) :=
  [field (sweepFp l) 18 i,field (sweepFp l) 19 n]++(low d k i n).regs++payload l B U s

theorem stage {m d k total} (l : Layout m d k total) (B : Mat m d) (U : Change d) (s : Ledger) (top i n : ℕ) (fits : SlideArena.Prefix s.calls total) :
    Paid (seqs putArgs) (area l top) (SlideSweep.args (view l B top) k U s i n)
      (SlideShort.WithHistory l (staged l B U s i n) s.calls) 6 := by
  let S := (low d k i n).regs++payload l B U s
  let D : Finset ℕ := {155,sweepFp l+18,sweepFp l+19}
  have f : Rule (seqs putArgs) D S (staged l B U s i n) := by
    apply beginRule
    apply advance (store (sweepFp l) 18 i 6 (by decide))
    · slide_read_sources
    · intro i hi; simp [D] at *; tauto
    apply advance (store (sweepFp l) 19 n 7 (by decide))
    · sweep_frame_reads l
    · intro i hi; simp [D] at *; tauto
    exact finishRule (by sweep_frame_reads l)
  apply SlideInstall.keepPaid (SlideStraightCost.paid f (ok := rfl)) (by intro j hi; dsimp only [D] at hi; sweep_frame_bounds l)
  · intro u h
    obtain ⟨⟨⟨⟨ctx,log⟩,rd,rk⟩,ri⟩,rn,flag⟩ := h
    have r8 : (reg 8 0).Holds u := known_of_mem ctx (by simp [payload])
    exact (known_append _ _ _).mpr ⟨⟨(scalar_holds ..).mpr rd,(scalar_holds ..).mpr rk,(scalar_holds ..).mpr ri,
      (scalar_holds ..).mpr rn,r8,(scalar_holds ..).mpr flag,trivial⟩,ctx⟩
  · intro u v h fr out
    refine ⟨out,SlideDurable.keep fr ?_ h.1.1.1.2⟩
    intro j hi
    simp only [D,SlideDurable.words,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
    -- This prefix can lie anywhere below the caller frame.
    have nc := fits.count
    have nw := fits.data
    sweep_frame_bounds l

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
