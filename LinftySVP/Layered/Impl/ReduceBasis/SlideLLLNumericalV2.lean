import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLPassFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLFrozenFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost LLL Preprocessing FasterSVP.GDD26

open private C5.completion_unit_all C5.primal_unit_all C5.return_unit_all from LinftySVP.Layered.Proofs.C5.Slide

theorem passesFunded {m d p} (hp : 257<p) (B : Mat m d) (full : FullColRank B)
    (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ) (eqA : A=C5.applyChange B U) (af : FullColRank A) :
    Passes hp B n A U ops pk := by
  induction n generalizing A U ops pk with
  | zero => trivial
  | succ n ih =>
    let C := reduceSuffix A 0
    let V := updated A U
    let w := chargeWidth B A C V
    have paid := passFunded hp B A U full eqA af n ops pk
    change passSteps hp B A U n ops pk+(4+swapFee m d)+12 ≤ arithmeticFee w at paid
    have rank : FullColRank C := fullColRank_mul_intMatrix A af _ (sizeReductionChange_isUnit A 0)
    have eqC : C=C5.applyChange B V := by
      dsimp only [V,updated]; rw [apply_combine,←eqA]; rfl
    cases choice : badPair C with
    | none =>
      simp only [Passes,show badPair (reduceSuffix A 0)=none from choice]
      change passSteps hp B A U n ops pk ≤ arithmeticFee w-12
      omega
    | some ijs =>
      obtain ⟨i,j⟩ := ijs
      simp only [Passes,show badPair (reduceSuffix A 0)=some (i,j) from choice]
      constructor
      · change passSteps hp B A U n ops pk ≤ arithmeticFee w-(4+swapFee m d)
        omega
      · apply ih (swap C i j) (swap V i j)
        · rw [apply_swap,←eqC]
        · exact rank.comp (Equiv.swap i j) (Equiv.swap i j).injective

/-- The exact startup and every taken LLL pass are paid from their own frozen
fees for any full-column-rank rectangular matrix, including zero columns. -/
theorem numerical {m d p} (hp : 257<p) (B : Mat m d) (full : FullColRank B) : Numerical hp B :=
  ⟨initialFunded hp B full,passesFunded hp B full _ _ _ _ _ (by simp [C5.applyChange_eq,intMatrixRat]) full⟩

theorem installNumerical {m d p} (hp : 257<p) (a : SlidePort.Args m d) (ad : SlideOracleV2.Admissible a.basis) :
    Numerical hp (SlideInstall.tailBasis a) := by
  have pos := ad.positive
  exact numerical hp _ (block_rank _ (fullColRank_mul_intMatrix _ ad.independent _ (C5.completion_unit_all a.coeff)) 1 (d-1) (by omega))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
