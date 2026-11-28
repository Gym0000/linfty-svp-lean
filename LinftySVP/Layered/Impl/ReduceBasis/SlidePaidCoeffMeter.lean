import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def vectorFee (d W : ℕ) := 1+SlideMeasure.cost d (15+5*W)

theorem digit_le_width {d} (z : Coeff d) (i : Fin d) : (z i).natAbs.size ≤ zwidth z := by
  have one := Finset.single_le_sum (s := Finset.univ) (f := fun j => (z j).natAbs.size+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold zwidth; omega

private theorem paidVectorCell {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (j : Fin d) (c : ℤ) :
    PaidRule vectorCell vecTemps (scalar 139 c::reg 61 j.val::vectorArgs p z)
      [scalar 139 (c+(z j).natAbs.size+1)] (15+5*zwidth z) := by
  have run : PaidRule vectorCell vecTemps (scalar 139 c::reg 61 j.val::vectorArgs p z)
      [scalar 139 (c+(z j).natAbs.size+1)] (4+((9+5*(z j).natAbs.size)+(2+0))) := by
    apply startPaid
    slide_digit_step advancePaid (SlideStraightCost.paid (vectorRead z p hp j) (show SlideStraightCost.price (MV.getZ 63 170 61)=some 4 from rfl))
    slide_digit_step advancePaid (paidBits 63 65 (z j))
    slide_digit_step advancePaid (SlideStraightCost.paid (vectorDigit (z j) c) (show SlideStraightCost.price (Layered.block vectorAdd)=some 2 from rfl))
    exact finishPaid (by slide_digit_reads)
  exact run.widen (fun _ => id) (fun _ => id) (by have := digit_le_width z j; omega)

private theorem paidVectorLoop {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    PaidRule (MV.times 61 62 MV.rank vectorCell) (MV.cursors 61 62 ∪ vecTemps) (scalar 139 1::vectorArgs p z)
      [reg 139 (zwidth z)] (SlideMeasure.cost d (15+5*zwidth z)) := by
  let common := vectorArgs p z
  let f (i : Fin d) : ℤ := (z i).natAbs.size+1
  let val k : ℤ := 1+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 61 62 ∨ D=vecTemps) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,vectorArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide)
                    | (apply parkCoeff; intro i lo hi; simp [MV.cursors,vecTemps,show ctl=256 from rfl]; omega)
  have run := paidAccum 61 62 MV.rank 139 _ d (15+5*zwidth z) val common vecTemps (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [common,vectorArgs,literals,MV.rank])
    (by simp [common,vectorArgs,literals]) (by simp [common,vectorArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j; rw [show val (j.val+1)=val j.val+(z j).natAbs.size+1 by simp [val,LLL.sum_step,f,add_assoc]]
      exact paidVectorCell z p hp j (val j.val))
  have value : val d=(zwidth z : ℤ) := by simp [val,f,zwidth]
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,common,reg,show (139 : R).val=139 from rfl] using run

theorem paidVector {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    PaidRule (MV.coeffWidth 170 139) Bank (vectorArgs p z) [reg 139 (zwidth z)] (vectorFee d (zwidth z)) := by
  rw [show vectorFee d (zwidth z)=1+(SlideMeasure.cost d (15+5*zwidth z)+0) by simp [vectorFee]]
  apply startPaid
  have begin : PaidRule (op (.const 139 1)) {139} [] [scalar 139 1] 1 :=
    SlideStraightCost.paid (litReg 139 1) rfl
  slide_digit_step advancePaid begin
  slide_digit_step advancePaid (paidVectorLoop z p hp)
  exact finishPaid (by slide_digit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
