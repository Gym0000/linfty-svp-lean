import LinftySVP.Layered.Proofs.C5.Cost
import LinftySVP.Layered.Impl.ReduceBasis.SlideSteps

/-! The column program uses the same projected block, selected coefficient,
suffix change and charges as the frozen model. The LLL in a round is the
one inside install, applied to its projected free tail. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Model C5 Preprocessing FasterSVP.GDD26
open private C5.projected_block from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def projectedBlock {n} (B : RationalBasis n) (j : Fin n) := C5.block B j.val (n-j.val)

def chosenChange {n} (B : RationalBasis n) (j : Fin n) :=
  let M := projectedBlock B j
  (C5.install M (selectCoeff M).out).out

def lifted {n} (B : RationalBasis n) (j : Fin n) :=
  liftSuffix B j (chosenChange B j)

theorem round_out {n} (B : RationalBasis n) (j : Fin n) :
    (oneRound B j).out = reduceSuffix (lifted B j) j.val := by
  simp only [oneRound, Bind.bind, Pure.pure, paid, C5.ArithmeticProof.matRead,
    C5.projected_block, lifted, chosenChange, projectedBlock]

/-- Both arithmetic charges remain available to the parent for the actual
projection, lifting, suffix pass, and call management on this round. -/
theorem round_work {n} (B : RationalBasis n) (j : Fin n) :
    let M := projectedBlock B j
    let z := selectCoeff M
    let U := C5.install M z.out
    let C := lifted B j
    let S := reduceSuffix C j.val
    (oneRound B j).work =
      arithmeticFee (width B + width M) + z.work + U.work +
      arithmeticFee (width B + width C + width S + width (intMatrixRat U.out)) := by
  simp only [oneRound, C5.ArithmeticProof.matRead, C5.projected_block, lifted, chosenChange,
    projectedBlock, Bind.bind, arithmetic, Pure.pure, paid, Run.work,
    List.nil_append,List.append_nil,List.map_append,List.sum_append,Nat.add_zero]
  omega

theorem rounds_next {n} (A : RationalBasis n) (j : Fin n) :
    (rounds A (j.val+1)).out = (oneRound (rounds A j.val).out j).out ∧
    (rounds A (j.val+1)).work = (rounds A j.val).work + (oneRound (rounds A j.val).out j).work := by
  rw [rounds, SlideSteps.work_bind]
  simp only [j.isLt, ↓reduceDIte, Bind.bind, and_self]

theorem final_out {n} (A : RationalBasis n) :
    (runReduction A).out = reduceSuffix (rounds A n).out 0 := by
  simp only [runReduction, C5.ArithmeticProof.matRead, Bind.bind, arithmetic]

theorem final_work {n} (A : RationalBasis n) :
    (runReduction A).work = (rounds A n).work +
      arithmeticFee (width (rounds A n).out + width (reduceSuffix (rounds A n).out 0)) := by
  simp only [runReduction, C5.ArithmeticProof.matRead, Bind.bind, arithmetic, Run.work,
    List.append_nil]
  omega

/-- The quotient computed by the integer RAM in the large-rank branch. -/
theorem blockLength_eq (d : ℕ) : blockLength d = (2*d+2)/3 := by
  have lower : 2*(d : ℚ)/3 ≤ blockLength d := Nat.le_ceil _
  have upper : (blockLength d : ℚ) < 2*(d : ℚ)/3+1 := Nat.ceil_lt_add_one (by positivity)
  have h₁ : 2*d ≤ 3*blockLength d := by exact_mod_cast (by linarith : 2*(d : ℚ) ≤ 3*blockLength d)
  have h₂ : 3*blockLength d < 2*d+3 := by exact_mod_cast (by linarith : 3*(blockLength d : ℚ) < 2*d+3)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
