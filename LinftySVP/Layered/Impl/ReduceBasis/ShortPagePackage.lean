import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourExecution
import LinftySVP.Layered.Impl.ReduceBasis.PlacementsV2Short

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideShort

/-- The provider's reservation law is needed only on full-column-rank inputs
with a positive number of columns no larger than the number of rows. -/
abbrev Physical (s : SlideOracleV2.Interface (@exactMV)) (cells words : ℕ → ℕ → ℕ → ℕ) :=
  ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p →
    Placements.RelativeCall₂ s p B (cells m d (width B)) (words m d (width B))

theorem short_queries_admissible {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    ∀ q ∈ (shortVia (@exactMV) B k).calls, SlideOracleV2.Admissible q.basis :=
  SlideOracleV2.shortVia_calls _ _ (SlideOracleV2.round_suffix A reach.1.1 j) _
    (block_range large).1 (block_range large).2.1 (mv_exact _)

private theorem direct_width_original {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) :
    width (Top.projectedBlock (rounds A j.val).out j) ≤ (a.n+a.S+2)^721 := by
  let x := a.n+a.S+2
  have four : 2^2 ≤ x := by
    have pos := a.valid.1
    have sz := Preprocessing.Encoding.basis_dim_le_size a.B
    change a.n ≤ a.S at sz
    dsimp [x]; omega
  have h : 2^462 ≤ x^231 := by
    rw [show (462:ℕ)=2*231 by decide,pow_mul]
    exact Nat.pow_le_pow_left four _
  calc
    _ ≤ (C5.Widths.scale a)^462 := C5.Widths.projected_power reach j
    _ ≤ (2*x)^462 := Nat.pow_le_pow_left (scale_linear a) _
    _ ≤ x^231*x^462 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ h
    _ ≤ x^721 := by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)

theorem selected_sizes₂ {cells words : ℕ → ℕ → ℕ → ℕ} (poly : ChildPolynomial cells words)
    {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A) (j : Fin a.n) :
    let B := Top.projectedBlock (rounds A j.val).out j
    ∀ q ∈ (selectCoeff B).calls, cells q.rows q.rank (width q.basis) ≤ Placements.cellCap a ∧
      words q.rows q.rank (width q.basis) ≤ stdWidth a := by
  intro B q hit
  by_cases small : a.n-j.val < 64
  · rw [show selectCoeff B=query (@exactMV) B from ite_eq_left small] at hit
    change q ∈ [SlideHistory.record (@exactMV) B] at hit
    obtain rfl := List.mem_singleton.mp hit
    change cells a.n (a.n-j.val) (width B) ≤ _ ∧ words a.n (a.n-j.val) (width B) ≤ _
    let x := a.n+a.S+2
    have hn : a.n ≤ x := by dsimp [x]; omega
    have d := Nat.sub_le a.n j.val
    constructor
    · apply (poly.spaceLaw ..).trans
      apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d)
      exact (reservation_polynomial (by (dsimp [x]; omega)) hn (d.trans hn) (direct_width_original reach j) (by decide) ..).trans
        (Nat.pow_le_pow_right (by omega) poly.spaceDegree)
    · apply (poly.wordLaw ..).trans
      apply C5.Widths.std _ poly.wordDegree
      exact reservation_polynomial (C5.Widths.two a) (C5.Widths.dimension a) (d.trans (C5.Widths.dimension a))
        (C5.Widths.raise (C5.Widths.two a) (C5.Widths.projected_power reach j) (by decide : 462 ≤ 618)) (by decide) ..
  · rw [show selectCoeff B=shortVia (@exactMV) B (blockLength (a.n-j.val)) from ite_eq_right small] at hit
    exact selected_sizes poly reach j (by omega) q hit

theorem relativeProvider₂_of_package {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (physical : Physical s cells words) (poly : ChildPolynomial cells words) : Placements.RelativeProvider₂ s :=
  Placements.relativeProvider₂_of_size_bounds cells words physical (fun _ _ reach => selected_sizes₂ poly reach)

theorem relativeProvider_of_package {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (physical : Physical s cells words) (poly : ChildPolynomial cells words) : Placements.RelativeProvider s := by
  let h := relativeProvider₂_of_package physical poly
  intro a A reach j q hit p hp
  exact (h.call a A reach j q hit p hp).inPage (Nat.le_add_right p _) le_rfl le_rfl

theorem execution_of_tours₂ {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (physical : Physical s cells words) (poly : ChildPolynomial cells words) (visits : TourResources s) :
    Placements.ShortPageExecution s := by
  apply execution s
  intro a A reach j large fp high B k l r calls
  have fits := Placements.shortCallsFit₂_of_relative (relativeProvider₂_of_package physical poly) reach j large fp high
  exact ⟨called_of_slide_page s reach j large fp high ((body_of_tours visits) a A reach j large fp high calls),
    suffix_page s reach j large fp high fits.finalCall⟩

theorem shortPlacements_of_package {s : SlideOracleV2.Interface (@exactMV)} {cells words}
    (physical : Physical s cells words) (poly : ChildPolynomial cells words) (visits : TourResources s) :
    SlideTopV2.ShortPlacements s :=
  Placements.shortPlacements_of_relative (relativeProvider_of_package physical poly) (execution_of_tours₂ physical poly visits)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
