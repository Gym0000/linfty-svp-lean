import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueryWidths
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageCalled

/-! Concrete size-law consumer for all actual oracle requests, with the
reserved descriptor and payload history paid before every child. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 SlideShort

structure ChildPolynomial (cells words : ℕ → ℕ → ℕ → ℕ) where
  spaceConst : ℕ
  spaceDim : ℕ
  spaceWidth : ℕ
  wordConst : ℕ
  wordDim : ℕ
  wordWidth : ℕ
  spaceLaw : ∀ m d W, cells m d W ≤ 3^d*(spaceConst*(m+d+2)^spaceDim*(W+2)^spaceWidth)
  wordLaw : ∀ m d W, words m d W ≤ wordConst*(m+d+2)^wordDim*(W+2)^wordWidth
  spaceDegree : spaceConst.size+3*spaceDim+722*spaceWidth ≤ 1900
  wordDegree : wordConst.size+3*wordDim+619*wordWidth ≤ 1536

theorem selected_sizes {cells words : ℕ → ℕ → ℕ → ℕ} (poly : ChildPolynomial cells words)
    {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    ∀ Q ∈ (shortVia (@exactMV) B k).calls,
      cells Q.rows Q.rank (width Q.basis) ≤ 3^a.n*(a.n+a.S+2)^1900 ∧
      words Q.rows Q.rank (width Q.basis) ≤ stdWidth a := by
  intro B k Q occurs
  let x := a.n+a.S+2
  have hn : a.n ≤ x := by dsimp [x]; omega
  obtain ⟨dim,kn,word,heap⟩ := all_query_widths reach j large Q occurs
  constructor
  · apply (poly.spaceLaw ..).trans
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) kn)
    exact (reservation_polynomial (by (dsimp [x]; omega)) (dim ▸ hn) (kn.trans hn) heap (by decide) ..).trans
      (Nat.pow_le_pow_right (by omega) poly.spaceDegree)
  · apply (poly.wordLaw ..).trans
    apply C5.Widths.std _ poly.wordDegree
    exact reservation_polynomial (C5.Widths.two a) (dim ▸ C5.Widths.dimension a) (kn.trans (C5.Widths.dimension a))
      word (by decide) ..

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
