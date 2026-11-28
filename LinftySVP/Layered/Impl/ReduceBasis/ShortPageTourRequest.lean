import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourVisits
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourAsk
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourSizes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideSteps Preprocessing FasterSVP.GDD26
open private C5.SlideState from LinftySVP.Layered.Proofs.C5.Cost
open private ShortPage.loop_words from LinftySVP.Layered.Impl.ReduceBasis.ShortPageTrajectory

structure TourRequest where
  a : Input
  A : RationalBasis a.n
  reach : Top.ReachableRequest a A
  j : Fin a.n
  large : 64 ≤ a.n-j.val
  fp : ℕ
  high : 257<fp

namespace TourRequest
variable (c : TourRequest)
abbrev d := c.a.n-c.j.val
noncomputable abbrev B := Top.projectedBlock (rounds c.A c.j.val).out c.j
noncomputable abbrev k := blockLength c.d
noncomputable abbrev fuel := SlideInner.bitsOfVolume c.B c.k+1
noncomputable abbrev run := slideLoop (@exactMV) c.B c.k c.fuel 1
noncomputable abbrev hist := (slide (@exactMV) c.B c.k).calls
noncomputable abbrev layout := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs c.B c.k) c.fp c.high
noncomputable abbrev growth := (c.d+3)*(2*c.d+1)
noncomputable abbrev height := 2*width c.B+c.fuel*c.growth

theorem log_eq : c.run.calls=c.hist := by unfold hist; rw [SlideInner.slideModel]

theorem page_geometry (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    SlideArena.moveFp c.layout+96<w.hi ∧ c.a.n+1<w.hi := by
  have h := (numerical_in_page c.reach c.j c.large c.fp c.high).trans fit.1
  change c.layout.work+100*(c.a.n+2)^2 ≤ w.hi at h
  let d := c.d
  have le : d ≤ c.a.n := Nat.sub_le ..
  change c.layout.work+96+96+96+2*(d*d)+2*(d*d)+2*(c.a.n*d)+2*(c.a.n*d)+2*d+2*d+96+96<w.hi ∧ _
  constructor <;> nlinarith only [le,(Nat.mul_le_mul le le),(Nat.mul_le_mul_left c.a.n le),h,(c.large.trans (Nat.sub_le ..))]

theorem run_words (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    c.run.localOps.size ≤ (w.env 0).width ∧ c.run.peak.size ≤ (w.env 0).width := by
  obtain ⟨ops,pk⟩ := ShortPage.loop_words c.reach c.j c.large c.fp c.high w fit
  exact ⟨(Nat.size_le_size (Nat.le_succ c.run.localOps)).trans ops,
    (Nat.size_le_size (le_max_right (width c.B+SlideInner.bitsOfVolume c.B c.k) c.run.peak)).trans pk.peak⟩

theorem providers (s : SlideOracleV2.Interface (@exactMV)) :
    ∀ q ∈ c.hist, SlideVisitV2.Visit s (SlideVisitV2.ceiling s c.hist) q.basis :=
  SlideVisitV2.visit s c.B (SlideOracleV2.round_suffix c.A c.reach.1.1 c.j)
    (block_range c.large).1 (block_range c.large).2.1 (mv_exact _)

theorem innerBound (s : SlideOracleV2.Interface (@exactMV)) :
    SlideVisitV2.Bound c.layout (SlideVisitV2.ceiling s c.hist) (SlideVisitV2.innerTop s c.layout) :=
  (SlideVisitV2.bounded c.layout _).mono ((le_max_right ..).trans (le_max_right ..))
end TourRequest

/-- The transform, exact log prefix, room, and charges supplied by the visiting
sweep or dual branch. The two branches have different physical child frames. -/
structure MoveSite (c : TourRequest) where
  U : Change c.d
  i : ℕ
  r : ℕ
  dual : Bool
  past : List Query
  inside : i+r ≤ c.d
  two : 2≤r
  state : C5.SlideState c.B U c.height
  hit : SlideArena.Prefix (past++(moveAt (@exactMV) c.B U i r dual).calls) c.hist
  ops : (moveAt (@exactMV) c.B U i r dual).localOps ≤ c.run.localOps
  peak : (moveAt (@exactMV) c.B U i r dual).peak ≤ c.run.peak

namespace MoveSite
variable {c : TourRequest} (v : MoveSite c)
noncomputable abbrev layout := SlideArena.moveLayout c.layout v.past v.r v.dual
  (SlideArena.moveRoom (@exactMV) c.B v.U c.layout v.past v.i v.r v.dual v.hit)
noncomputable abbrev block := C5.block (applyChange c.B v.U) v.i v.r
noncomputable abbrev result := moveAt (@exactMV) c.B v.U v.i v.r v.dual
end MoveSite

def MoveAccess (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (c : TourRequest) (v : MoveSite c), Placements.RunsInPage c.a c.fp (SlideVisitV2.moveAtText s.code)
    (SlideMove.entry v.layout c.B v.U v.i v.dual)

theorem MoveSite.runP {s : SlideOracleV2.Interface (@exactMV)} (access : MoveAccess s)
    {c : TourRequest} (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    Top.PFrag w (SlideVisitV2.moveAtText s.code)
      (SlideMove.region v.layout (SlideVisitV2.moveTop (SlideVisitV2.ceiling s c.hist) v.layout v.dual))
      (SlideMove.entry v.layout c.B v.U v.i v.dual) (SlideMove.returned v.layout v.result)
      (SlideVisitV2.movePrice (@exactMV) v.layout c.B v.U v.i v.dual) :=
  recoverPaid (SlideVisitV2.move (@exactMV) s v.layout c.B v.U v.i v.dual
    (SlideVisitV2.atMove (c.providers s) c.B v.U v.dual v.hit)) (access c v w fit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
