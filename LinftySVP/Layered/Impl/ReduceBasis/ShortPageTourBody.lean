import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVisitedSweep
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourOpen
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourDualCall

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open SlideArena (tables sweepFp moveFp)
open private C5.SlideState C5.SlideState.mono from LinftySVP.Layered.Proofs.C5.Cost

def CandidateRuns : Prop :=
  ∀ (c : TourRequest) {f U z}, TourOccurrence (@exactMV) c.B c.k c.fuel (f+1) U z →
    let p := primalSweep (@exactMV) c.B c.k U
    let q := moveAt (@exactMV) c.B p.out 1 (c.d-c.k) true
    Placements.RunsInPage c.a c.fp (seqs SlideTour.bodyTexts)
      (SlideShort.WithHistory c.layout (SlideTourFrame.beforeCompare c.layout c.B z.calls p q)
        ((z.calls++p.calls)++q.calls))

theorem tourBodies_of_moves {s : SlideOracleV2.Interface (@exactMV)} (moves : MoveAccess s) (compare : CandidateRuns) :
    VisitedTourBodies s := by
  intro a A reach j large fp high B k l f n U z visit w fit u hu
  let c : TourRequest := ⟨a,A,reach,j,large,fp,high⟩
  change TourOccurrence (@exactMV) c.B c.k c.fuel (n+1) U z at visit
  let p := C5.primalSweep (@exactMV) c.B c.k U
  let q := C5.moveAt (@exactMV) c.B p.out 1 (c.d-c.k) true
  obtain ⟨hit,ops,peak⟩ := visit.head
  rw [c.log_eq] at hit
  have ix := SlideTourFrame.itinerary _ c.B U z.calls hit
  obtain ⟨hq,hk,kd⟩ := block_range large
  change 2 ≤ c.d-c.k at hq
  change c.d-c.k ≤ c.k at hk
  change c.k ≤ c.d at kd
  have rank := C5.Widths.projected_rank reach j
  have left : c.fuel-(n+1)+1≤c.fuel := by have := visit.remaining.1; omega
  have x := Nat.mul_le_mul_right c.growth left
  rw [Nat.succ_mul] at x
  have y := Nat.mul_le_mul_right (2*c.d+1) (show c.d+2≤c.d+3 by omega)
  change _≤c.growth at y
  have state : C5.SlideState c.B p.out c.height := by
    apply C5.SlideState.mono (sweep_state _ c.B rank hq hk (mv_exact _) U (visit.height rank hq hk (mv_exact _)))
    change 2*width c.B+(c.fuel-(n+1))*c.growth+(c.d+2)*(2*c.d+1)≤2*width c.B+c.fuel*c.growth
    omega
  rw [SlideTourFrame.model] at ops peak
  change z.ops+(p.localOps+q.localOps+_) ≤ c.run.localOps at ops
  change max z.peak (max (max p.peak q.peak) _) ≤ c.run.peak at peak
  let site : MoveSite c := ⟨p.out,1,c.d-c.k,true,z.calls++p.calls,by omega,hq,state,ix,(show q.localOps ≤ c.run.localOps by omega),(show q.peak ≤ c.run.peak by omega)⟩
  obtain ⟨room,mw⟩ := c.page_geometry w fit
  change sweepFp c.layout+96+96<w.hi at room
  have dn : c.d ≤ c.a.n := Nat.sub_le ..
  have dh : c.d<w.hi := dn.trans_lt (by omega)
  have kh := kd.trans_lt dh
  obtain ⟨bill,pk⟩ := c.run_words w fit
  have first := invokeSweepP w (@exactMV) _ c.layout c.B U z.calls _ _ ix.left (by omega) (by omega) dh kh
    ((Nat.size_le_size (show p.localOps≤c.run.localOps by omega)).trans bill)
    ((Nat.size_le_size (show p.peak≤c.run.peak by omega)).trans pk) (visitedSweepP moves c w fit visit)
  have last := dualMoveCallP w (@exactMV) s c.layout c.B z.calls p ix (by omega) (by omega) dh
    ((Nat.size_le_size (show p.localOps+q.localOps≤c.run.localOps by omega)).trans bill)
    ((Nat.size_le_size (show max p.peak q.peak≤c.run.peak by omega)).trans pk) (site.runP moves w fit)
  obtain ⟨u₁,h₁,openFrame,_,_,start⟩ := (tourOpenP w c.layout c.B U z.calls hit.left (by change sweepFp c.layout<w.hi; omega) (by omega) dh kh) u hu
  obtain ⟨u₂,h₂,sweepCall,_,_,afterSweep⟩ := first u₁ start
  obtain ⟨u₃,h₃,dualCall,_,_,afterDual⟩ := last u₂ afterSweep
  obtain ⟨out,h₄,decideMove⟩ := compare c visit w fit u₃ afterDual
  exact ⟨out,h₁+(h₂+(h₃+h₄)),SlideLink.steps (SlideCalls.enterNested::SlideTourFrame.allocs.map SlideFrame.Action.text)
    _ (openFrame.seq (sweepCall.seq (dualCall.seq decideMove)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
