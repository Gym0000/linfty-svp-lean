import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSweep
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelNestedAsk
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelPhases

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort SlideInner ShortPage
open Preprocessing FasterSVP.GDD26
open private C5.SlideState C5.SlideState.mono C5.move_columns from LinftySVP.Layered.Proofs.C5.Cost
open private C5.moveAt_unit from LinftySVP.Layered.Proofs.C5.Slide
open private visitPrefix from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVisits
open private loopWords from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunTours
attribute [local irreducible] C5.slide C5.primalSweep C5.moveAt C5.tour C5.slideLoop

def shortHeight {m d} (D : Mat m d) := 2*width D+(bitsOfVolume D (half d)+1)*((d+3)*(2*d+1))

/-- The before and after states, the itinerary and the counters refer to a single move. -/
structure ShortMoveSite {m d} (w : Window) (D : Mat m d) (U : Change d) (past : List Query)
    (i r : ℕ) (dual : Bool) : Prop where
  two : 2 ≤ r
  inside : i+r ≤ d
  state : C5.SlideState D U (shortHeight D)
  result : C5.SlideState D (moveAt (@basicMV) D U i r dual).out (shortHeight D)
  visit : SlideArena.Prefix (past++(moveAt (@basicMV) D U i r dual).calls) (slide (@basicMV) D (half d)).calls
  bill : (moveAt (@basicMV) D U i r dual).localOps.size ≤ (w.env 0).width
  peak : (moveAt (@basicMV) D U i r dual).peak.size ≤ (w.env 0).width

theorem shortMovesAtSites {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (w : Window) (fit : (shortBudget₂ child D).fits w) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    (∀ U past i r dual, ShortMoveSite w D U past i r dual → ShortMoveBody w D l U past i r dual) →
      ShortTourMoves D child high w := by
  intro l body
  unfold ShortTourMoves
  intro o k q layout n U z occ
  let first := moveAt o D U 0 q false
  let mid := moveAt o D first.out q (d-q) false
  let sw := primalSweep o D k U
  let last := moveAt o D sw.out 1 q true
  let f := bitsOfVolume D k+1
  let full := slideLoop o D k f 1
  let inc := 2*d+1
  let g := (d+3)*inc
  let h := 2*width D+(f-(n+1))*g
  obtain ⟨hq,hk,kd⟩ := SlideOracleV2.half_range large
  have start : C5.SlideState D U h := occ.height ad.independent hq hk (basic_exact _)
  have after {V : Change d} {a i r} (st : C5.SlideState D V a) (size : i+r ≤ d) (pos : 0<r) (flag : Bool) :
      C5.SlideState D (moveAt o D V i r flag).out (a+inc) :=
    ⟨C5.moveAt_unit _ D _ st.1 size flag,C5.move_columns _ D ad.independent _ st.1 st.2 i r size pos le_rfl (basic_exact _) flag⟩
  have one : C5.SlideState D first.out (h+inc) := after start (by omega) (by omega) false
  have two : C5.SlideState D mid.out (h+inc+inc) := after one (by omega) (by omega) false
  have eq : sw=(_ >>= _) := shortHalfSweep o D U
  have outEq : sw.out=mid.out := by rw [eq]; rfl
  have cut : 1+q ≤ d := by dsimp only [q,k,half]; omega
  have third : C5.SlideState D last.out (h+inc+inc+inc) := after (outEq ▸ two) cut (by omega) true
  have up := Nat.mul_le_mul_right g (show f-(n+1)+1 ≤ f by omega)
  rw [Nat.add_mul,one_mul] at up
  have add3 : inc+inc+inc ≤ g := by dsimp [g]; nlinarith
  have edge : h+inc+inc+inc ≤ shortHeight D := by change _ ≤ 2*width D+f*g; dsimp only [h]; omega
  have log : sw.calls=first.calls++mid.calls := congrArg Run.calls eq
  have ops : sw.localOps=first.localOps+mid.localOps := congrArg Run.localOps eq
  have peaks : sw.peak=max first.peak mid.peak := congrArg Run.peak eq
  have ile := SlideTourFrame.itinerary o D U z.calls (visitPrefix occ)
  have l₂ : SlideArena.Prefix ((z.calls++first.calls)++mid.calls) (slide o D k).calls := by
    rw [List.append_assoc,←log]; exact ile.left
  obtain ⟨_,oo,pp⟩ := occ.head
  rw [SlideTourFrame.model] at oo pp
  change z.ops+(sw.localOps+last.localOps+_) ≤ full.localOps at oo
  change max z.peak (max (max sw.peak last.peak) _) ≤ full.peak at pp
  obtain ⟨bb,rep⟩ := loopWords D large ad child high w ((shortBudget₂_covers child D).fits fit)
  have pw := (Nat.size_le_size (le_max_right (width D+bitsOfVolume D k) full.peak)).trans rep.peak
  have costs {a} (ha : a ≤ full.localOps+1) := (Nat.size_le_size ha).trans bb
  have pks {a} (ha : a ≤ full.peak) := (Nat.size_le_size ha).trans pw
  refine ⟨body _ _ _ _ _ ⟨hq,by omega,C5.SlideState.mono start (by omega),C5.SlideState.mono one (by omega),
    l₂.left,costs (a := first.localOps) (by omega),pks (a := first.peak) (by omega)⟩,?_⟩
  exact ⟨body _ _ _ _ _ ⟨by omega,by omega,C5.SlideState.mono one (by omega),C5.SlideState.mono two (by omega),
    l₂,costs (a := mid.localOps) (by omega),pks (a := mid.peak) (by omega)⟩,body _ _ _ _ _ ⟨hq,cut,C5.SlideState.mono (outEq ▸ two) (by omega),
    C5.SlideState.mono third edge,ile,costs (a := last.localOps) (by omega),pks (a := last.peak) (by omega)⟩⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
