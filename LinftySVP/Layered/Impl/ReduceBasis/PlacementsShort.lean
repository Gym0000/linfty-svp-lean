import LinftySVP.Layered.Impl.ReduceBasis.PlacementsRelative
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortFundedV2

/-! Separate the remaining page-access proof from the already published
shortVia simulation and accounting. Equality of the actual return memory
and exit count transfers all semantic and charging facts to the page run. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

def pageBudget (a : Input) (fp fee : ℕ) : Budget :=
  ⟨fee, fp + page a.n a.S, stdWidth a + addressBits (fp + page a.n a.S) + 2⟩

theorem pageBudget_relative (a : Input) (fp fee : ℕ) :
    Top.RelativeBudget a fp (pageBudget a fp fee) := ⟨le_rfl, le_rfl⟩

/-- Only the actual bounded execution is requested here. Its result, frame,
counter, work bound, and history are recovered from the existing return law. -/
def RunsInPage (a : Input) (fp : ℕ) (t : Text) (pre : Memory → Prop) : Prop :=
  ∀ w, (pageBudget a fp 0).fits w → ∀ u, pre u →
    ∃ v k, Steps w t u v k

/-- Intersect the old semantic frame with the high-address frame proved by
the page execution. Both comparisons concern the very same code and seed. -/
theorem shortPath_in_page {m d} {s : SlideOracleV2.Interface (@exactMV)}
    {a : Input} {fp k : ℕ} {B : Mat m d}
    (old : SlideOracleV2.ShortWithin s fp B k)
    (access : RunsInPage a fp (MV.ChildText.short s.code)
      (Represents (facts (SlidePort.seed fp (SlideOracleV2.shortArgs B k) .shortVia)))) :
    SlideTopV2.RelativeShort s a fp B k := by
  obtain ⟨oldTop, oldBudget, previous⟩ := old
  let result := shortVia (@exactMV) B k
  let b := pageBudget a fp result.work
  refine ⟨fp + page a.n a.S, b, le_rfl, pageBudget_relative a fp result.work, ?_⟩
  intro w fit u entry
  obtain ⟨v,j,path⟩ := access w fit u entry
  obtain ⟨v₀,j₀,path₀,_,paid,frame,out⟩ :=
    previous oldBudget.window oldBudget.fits_window u entry
  obtain rfl : v = v₀ := uniqueMemory path path₀
  obtain rfl : j = j₀ := SlideFuel.count_unique path path₀
  have highFrame : SameOutside (Finset.range (fp + page a.n a.S)) u v := by
    let sample := pageBudget a fp 0
    obtain ⟨v₁,j₁,path₁⟩ := access sample.window sample.fits_window u entry
    obtain rfl : v = v₁ := uniqueMemory path path₁
    exact @Top.aboveHigh sample.window (MV.ChildText.short s.code) u v j₁ path₁
  refine ⟨v,j,path,paid,paid,?_,out⟩
  intro i outside
  by_cases high : fp + page a.n a.S ≤ i
  · exact highFrame i (by simpa only [Finset.mem_range, not_lt] using high)
  · apply frame i
    simp only [Finset.mem_union, Finset.mem_Ico] at outside ⊢
    omega

/-- Exact remaining physical premise for cslide. The antecedent supplies
the relative provider reservations on every query of this short invocation.
The conclusion asks only for Steps in each fitting public-sized window. -/
def ShortPageExecution (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n), 64 ≤ a.n-j.val → ∀ fp : ℕ, 257 < fp →
      let B := Top.projectedBlock (rounds A j.val).out j
      let k := blockLength (a.n-j.val)
      (∀ q : Query, q ∈ (shortVia (@exactMV) B k).calls →
        ∀ p : ℕ, 257 < p → SlideTopV2.RelativeCall s a p q.basis) →
      RunsInPage a fp (MV.ChildText.short s.code)
        (Represents (facts (SlidePort.seed fp (SlideOracleV2.shortArgs B k) .shortVia)))

theorem shortPlacements_of_relative {s : SlideOracleV2.Interface (@exactMV)}
    (relative : RelativeProvider s) (access : ShortPageExecution s) :
    SlideTopV2.ShortPlacements s := by
  intro a A reachable j large fp high
  let B := Top.projectedBlock (rounds A j.val).out j
  let k := blockLength (a.n-j.val)
  obtain ⟨hq,hk,_⟩ := block_range large
  have ad := SlideOracleV2.round_suffix A reachable.1.1 j
  apply shortPath_in_page (SlideVisitV2.returns s fp B k ad hq hk (mv_exact _) high)
  exact access a A reachable j large fp high
    (fun q occurs p hp => short_queries_relative relative reachable j large q occurs p hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Placements
