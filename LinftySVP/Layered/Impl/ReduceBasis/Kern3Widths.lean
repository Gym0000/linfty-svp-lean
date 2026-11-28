import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLFinal
import LinftySVP.Layered.Proofs.C5.WidthsExplicitPassOperands

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern Kern2
open private LLLCache.broad from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

/-- Cover the arena and its last cache descriptor, including the empty table. -/
def addressTop (p m d : ℕ) := max (LLL.limit p m d) (LLL.cacheBase p m d + 5)

/-- Rational operands of the three products at every step of the potential fold. -/
structure PotentialWidths {m d : ℕ} (B : Mat m d) (V : ℕ) : Prop where
  partialWidth : ∀ k, Rational.Width (LLL.partialPotential (denominator B) B k) V
  prefixWidth : ∀ k, k ≤ d → Rational.Width (prefixVolume (denominator B) B k) V
  step : ∀ j : Fin d, let D := denominator B
    Rational.Width (gsSq B j) V ∧ Rational.Width (prefixVolume D B j.val * gsSq B j) V ∧
      Rational.Width ((D : ℚ) * D) V

/-- Address, Gram, cleared-potential and ledger bounds of the initial state. -/
structure StartWidths (T X p m d : ℕ) (B : Mat m d) : Prop where
  room : addressTop p m d ≤ T
  address : T.size ≤ X
  rows : m ≤ T
  fuel : LLL.initialFuel B ≤ T
  gram : GramWidth B (SlideSizeBounds.dataWidth B)
  operands : Widths m (SlideSizeBounds.dataWidth B) X
  denominator : (C5.denominator B).size ≤ X
  potential : PotentialWidths B (SlideLLL.potentialWidth B)
  product : 2 * SlideLLL.potentialWidth B + 1 ≤ X
  initial : (LLL.initialWidth B).size ≤ X
  ledger : (1 + arithmeticFee (LLL.initialWidth B)).size ≤ X

/-- Widths at choice time. The cache is built on the size-reduced matrix. -/
structure ChooseWidths (X : ℕ) {m d : ℕ} (A : Mat m d) : Prop where
  gram : GramWidth (reduceSuffix A 0) (SlideSizeBounds.dataWidth (reduceSuffix A 0))
  operands : Widths m (SlideSizeBounds.dataWidth (reduceSuffix A 0)) X
  lovasz : 5 * LLLCache.broad (BadPair.rows (reduceSuffix A 0)) + 5 ≤ X

/-- The caller supplies widths only at actually visited, positive-fuel states. -/
abbrev VisitBounds (X : ℕ) {m d : ℕ} (B : Mat m d) : Prop :=
  ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    ChooseWidths X A ∧ ∃ W W', VisitWidths X W W' B A U ops pk

theorem potentialWidths_of_rank {m d : ℕ} (B : Mat m d) (rank : FullColRank B) :
    PotentialWidths B (SlideLLL.potentialWidth B) := by
  have le : SlideVolume.volumeWidth B ≤ SlideLLL.potentialWidth B := by unfold SlideLLL.potentialWidth; omega
  refine ⟨SlideLLL.partialWidth B rank,fun k h => width_mono (SlideVolume.prefixWidth B rank h) le,?_⟩
  intro j
  obtain ⟨_,s,p,d⟩ := SlideVolume.operands B rank j
  exact ⟨width_mono s le,width_mono p le,width_mono d le⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
