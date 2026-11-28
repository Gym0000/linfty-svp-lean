import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterRow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def vectorArgs {d} (p : ℕ) (z : Coeff d) := literals++[reg 161 d,reg 170 p,coeff p z]
def vectorCell := seqs [MV.getZ 63 170 61,MV.bitLength 63 65,Layered.block vectorAdd]
def vecTemps : Finset ℕ := {48,50,51,63,65,139,ctl}

theorem vectorCellRule {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (j : Fin d) (c : ℤ) :
    Rule vectorCell vecTemps (scalar 139 c::reg 61 j.val::vectorArgs p z) [scalar 139 (c+(z j).natAbs.size+1)] := by
  apply beginRule
  slide_digit_step advance (vectorRead z p hp j)
  slide_digit_step advance (bitsRegs 63 65 (z j))
  slide_digit_step advance (vectorDigit (z j) c)
  exact finishRule (by slide_digit_reads)

private theorem vecLoop {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    Rule (MV.times 61 62 MV.rank vectorCell) (MV.cursors 61 62 ∪ vecTemps) (scalar 139 1::vectorArgs p z)
      [reg 139 (zwidth z)] := by
  let common := vectorArgs p z
  let f (i : Fin d) : ℤ := (z i).natAbs.size+1
  let val k : ℤ := 1+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 61 62 ∨ D=vecTemps) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,vectorArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide)
                    | (apply parkCoeff; intro i lo hi; simp [MV.cursors,vecTemps,show ctl=256 from rfl]; omega)
  have run := timesAccum 61 62 MV.rank 139 _ d val common vecTemps (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp [common,vectorArgs,literals,MV.rank])
    (by simp [common,vectorArgs,literals]) (by simp [common,vectorArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j
      rw [show val (j.val+1)=val j.val+(z j).natAbs.size+1 by simp [val,LLL.sum_step,f,add_assoc]]
      exact vectorCellRule z p hp j (val j.val))
  have value : val d=(zwidth z : ℤ) := by simp [val,f,zwidth]
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,common,reg,show (139 : R).val=139 from rfl] using run

theorem vectorMeter {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    Rule (MV.coeffWidth 170 139) Bank (vectorArgs p z) [reg 139 (zwidth z)] := by
  apply beginRule
  have init : Rule (op (.const 139 1)) {139} [] [scalar 139 1] := litReg 139 1
  slide_digit_step advance init
  slide_digit_step advance (vecLoop z p hp)
  exact finishRule (by slide_digit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
