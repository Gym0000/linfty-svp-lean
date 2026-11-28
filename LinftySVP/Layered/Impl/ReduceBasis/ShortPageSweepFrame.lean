import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweep
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideSweepFrame
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dsimp only [f] at *; sweep_open_reads l); (· intro i h; sweep_open_bounds l)))
theorem sweepOpenP {m d k total} (w : Window) (l : Layout m d k total) (B : Mat m d) (U : Change d) (past : List Query)
    (fits : SlideArena.Prefix past total) (top : ℕ)
    (room : sweepFp l+96<w.hi) (dh : d<w.hi) (kh : k<w.hi)
    (wide : ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ (w.env 0).width) :
    Top.PFrag w (seqs openTexts) (SlideSweepFrame.area l top) (SlideShort.WithHistory l (SlideSweepFrame.inputs l B U past) past)
      (SlideSweep.base (view l B top) k U (initialLedger past)) (SlideSweep.frameReserve d) := by
  let f := sweepFp l
  have hf : 257<f := by dsimp [f]; tour_arena_bounds l
  have first : ∃ fee, Top.PRule w (seqs openTexts) (openArea l) (SlideSweepFrame.inputs l B U past) [] fee := by
    eapply Exists.intro
    apply Top.beginP
    apply Top.advanceP (nestedStartP w f hf (by dsimp [f]; omega))
    · slide_read_sources
    · exact Finset.subset_union_left.trans Finset.subset_union_left
    apply Top.advanceP (Kern.copyPlaneP' w (SlideWire.changeGrid U) f 1 1 3 10 l.up (tables l).p hf
      (by tour_arena_bounds l) (by tour_arena_bounds l) (Or.inl (by dsimp [f]; tour_arena_bounds l))
      (by decide) (by decide) (Or.inr (by tour_arena_bounds l)) (by dsimp [f]; omega)
      (by decide) (by decide) (by decide) (by decide) dh dh (by tour_arena_bounds l) (by tour_arena_bounds l)
      (by tour_arena_bounds l) (by tour_arena_bounds l) wide)
    · dsimp only [f] at *; sweep_open_reads l
    · exact Finset.subset_union_right.trans Finset.subset_union_left
    adv (Top.loadP w f 1 d 4 hf (by dsimp [f]; omega) dh)
    adv (Top.loadP w f 5 k 5 hf (by dsimp [f]; omega) kh)
    exact Top.finishP (by slide_read_sources)
  obtain ⟨_,path⟩ := first
  apply recoverPaid (SlideSweepFrame.opening l B U past fits top)
  intro u hu
  exact (InstallWindow.ofPFrag path).safety u hu.1

theorem sweepStageP {m d k total} (w : Window) (l : Layout m d k total) (B : Mat m d) (U : Change d) (s : Ledger) (top i n : ℕ) (fits : SlideArena.Prefix s.calls total)
    (room : sweepFp l+96<w.hi) (ix : i<w.hi) (len : n<w.hi) :
    Top.PFrag w (seqs putArgs) (SlideSweepFrame.area l top) (SlideSweep.args (view l B top) k U s i n)
      (SlideShort.WithHistory l (SlideSweepFrame.staged l B U s i n) s.calls) 6 := by
  let S := (low d k i n).regs++payload l B U s
  let D : Finset ℕ := {155,sweepFp l+18,sweepFp l+19}
  have f : Top.PRule w (seqs putArgs) D S (SlideSweepFrame.staged l B U s i n) 6 := by
    have hf : 257<sweepFp l := by tour_arena_bounds l
    apply Top.beginP
    refine Top.PFrag.fee (f := 3+(3+0)) ?_ le_rfl
    apply Top.advanceP (Top.storeP w (sweepFp l) 18 i 6 (by decide) hf (by omega) ix)
    · slide_read_sources
    · intro i hi; simp [D] at *; tauto
    apply Top.advanceP (Top.storeP w (sweepFp l) 19 n 7 (by decide) hf (by omega) len)
    · sweep_frame_reads l
    · intro i hi; simp [D] at *; tauto
    exact Top.finishP (by sweep_frame_reads l)
  apply keepWindow f (by intro j hi; dsimp only [D] at hi; sweep_frame_bounds l)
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

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
