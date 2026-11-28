import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOpening
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueries
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageText

/-! Exact remaining resource interfaces after the discharged outer opening.
These hypotheses are not discharged by the functional or work proofs.
They are stated on the real intermediate memory, with its retained history. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort

attribute [local irreducible] C5.rounds C5.slide C5.shortVia C5.query
  SlideShort.projected SlideShort.measure

def StageResources (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ (j : Fin a.n), 64 ≤ a.n-j.val → ∀ fp : ℕ, ∀ high : 257 < fp,
      let B := Top.projectedBlock (rounds A j.val).out j
      let k := blockLength (a.n-j.val)
      let l := canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
      let r := C5.slide (@exactMV) B k
      (∀ q : Query, q ∈ (shortVia (@exactMV) B k).calls →
        ∀ p : ℕ, 257 < p → SlideTopV2.RelativeCall s a p q.basis) →
      Placements.RunsInPage a fp (SlideSelectedV2.called s) (Known (openingOut l B)) ∧
      Placements.RunsInPage a fp (suffixText s) (WithHistory l (live l low B r) r.calls)

/-- The semantic states at both joins come from cslide's same-run proofs.
No new semantic, work, or frame hypotheses accompany the two resource laws. -/
theorem execution (s : SlideOracleV2.Interface (@exactMV)) (stages : StageResources s) :
    Placements.ShortPageExecution s := by
  intro a A reachable j large fp high B k calls
  let args := SlideOracleV2.shortArgs B k
  let l := canonical (@exactMV) args fp high
  obtain ⟨hq,hk,_⟩ := block_range large
  obtain ⟨inside,finish⟩ := stages a A reachable j large fp high calls
  have oldChild := uniformPaid (SlideSelectedV2.innerCall (@exactMV) s B l
    (SlideVisitV2.innerTop s l) (SlideVisitV2.innerCharge (@exactMV) B l)
    (SlideVisitV2.inner (@exactMV) s B l (SlideOracleV2.round_suffix A reachable.1.1 j) hq hk (mv_exact _)))
  intro w fit u hu
  obtain ⟨u₁,n₁,first⟩ := opening_page reachable j large fp high w fit u hu
  obtain ⟨b₀,go₀⟩ := (uniformPaid (SlideShort.opening (@exactMV) args fp high))
  obtain ⟨u₀,_,same,_,_,opened⟩ := go₀ b₀.window b₀.fits_window u hu
  obtain rfl : u₁=u₀ := uniqueMemory first same
  obtain ⟨u₂,n₂,middle⟩ := inside w fit u₁ opened
  obtain ⟨b₁,go₁⟩ := oldChild
  obtain ⟨u₃,_,same,_,_,returned⟩ := go₁ b₁.window b₁.fits_window u₁ opened
  obtain rfl : u₂=u₃ := uniqueMemory middle same
  obtain ⟨v,n₃,last⟩ := finish w fit u₂ returned
  refine ⟨v,n₁+(n₂+n₃),?_⟩
  rw [short_text]
  exact SlideLink.steps openingTexts _ (first.seq (middle.seq last))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
