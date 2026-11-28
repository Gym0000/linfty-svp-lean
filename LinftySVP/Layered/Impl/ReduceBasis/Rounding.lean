import LinftySVP.Layered.Impl.Kit
import LinftySVP.Preprocessing.RoundingArithmetic

/-! Scalar nearest-integer step of descending size reduction. The numerator and
positive denominator in registers 10 and 11 need not have been reduced. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Rounding
open Algorithm Structured Kit Preprocessing

def ops : Ops := [.add 12 10 10, .add 12 12 11, .add 13 11 11, .ediv 12 12 13]
def code : Text := block ops

/-- Four placed instructions. Only 12 and 13 change, even with dirty scratch. -/
theorem run {w : Window} {m : Memory} {p : ℤ} {d B : ℕ}
    (num : m 10 = p) (den : m 11 = d) (pos : 0 < d)
    (wp : bits p ≤ B) (wd : bits (d : ℤ) ≤ B)
    (bankRoom : 13 < w.hi) (wordRoom : 3*B+2 ≤ (w.env 0).width) :
    let u := evalBlock ops m
    Steps w code m u 4 ∧ SameOutside {12,13} m u ∧
      u 12 = round ((p : ℚ) / d) ∧ bits (u 12) ≤ 3*B+2 := by
  obtain ⟨twice, shifted, divisor, output⟩ := rounding_intermediate_bits wp wd
  have digitWidth : addressBits d ≤ B := wd
  have safe : safeBlock w ops m := by
    simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      operands,memoryAddresses,Finsupp.update_apply,num,den,← two_mul]
    omega
  have written : writesIn {12,13} ops m := by simp [writesIn,ops,Named.Op.lower,bank,Op.writeAddress]
  have val : evalBlock ops m 12 = integerRound p d := by
    simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,num,den,integerRound,two_mul]
  exact ⟨Steps.block _ safe,evalBlock_frame written,val.trans (integerRound_eq_round _ _ pos),val ▸ output⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Rounding
