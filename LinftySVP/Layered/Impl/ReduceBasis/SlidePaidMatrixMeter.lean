import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterPayment

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing
local notation "Bank" => SlideDescriptors.bank
set_option maxRecDepth 6000

private theorem cellBits {m d} (B : Mat m d) (i : Fin m) (j : Fin d) :
    (B i j).num.natAbs.size+(B i j).den.size ≤ width B := by
  let f (i : Fin m) (j : Fin d) := (FasterSVP.GDD26.encRat (B i j)).length
  have col := Finset.single_le_sum (s := Finset.univ) (f := f i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have row := Finset.single_le_sum (s := Finset.univ) (f := fun r => ∑ c, f r c)
    (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
  have all := MV.width_formula B
  change ((width B : ℕ) : ℤ)=_+∑ r,∑ c, (f r c : ℤ) at all
  have whole : width B=LLL.shape m d+∑ r,∑ c,f r c := by exact_mod_cast all
  have word : f i j=3+2*((B i j).num.natAbs.size+(B i j).den.size) := by simp [f,Encoding.encRat_length]; omega
  omega

theorem paidMatrixCell {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) (i : Fin m) (j : Fin d) (c : ℤ) :
    PaidRule matrixCell MV.widthCellWrites (scalar 152 c::reg 61 j.val::rowArgs B p i)
      [scalar 152 (c+MV.cellBill (B i j))] (29+5*width B) := by
  let q := B i j
  let bills := 7+((9+5*q.num.natAbs.size)+((9+5*q.den.size)+(4+0)))
  have physical : PaidRule matrixCell MV.widthCellWrites (scalar 152 c::reg 61 j.val::rowArgs B p i)
      [scalar 152 (c+MV.cellBill q)] bills := by
    apply startPaid
    slide_digit_step advancePaid (SlideStraightCost.paid (matrixRead B p hp i j) (show SlideStraightCost.price (MV.basisCell 63 58 61)=some 7 from rfl))
    slide_digit_step advancePaid (paidBits 63 65 q.num)
    slide_digit_step advancePaid (paidBits 64 66 (q.den : ℤ))
    slide_digit_step advancePaid (SlideStraightCost.paid (matrixDigits q c) (show SlideStraightCost.price (Layered.block matrixAdd)=some 4 from rfl))
    exact finishPaid (by slide_digit_reads)
  exact physical.widen (fun _ => id) (fun _ => id) (by have h := cellBits B i j; dsimp [bills,q]; omega)

def rowFee (d W : ℕ) := SlideMeasure.cost d (29+5*W)
def matrixFee (m d W : ℕ) := (9+5*m.size)+(9+5*d.size)+6+SlideMeasure.cost m (rowFee d W)

private theorem paidRow {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) (i : Fin m) (c : ℤ) :
    PaidRule (MV.times 61 62 MV.rank matrixCell) MV.widthRowWrites (scalar 152 c::rowArgs B p i)
      [scalar 152 (c+∑ j, MV.cellBill (B i j))] (rowFee d (width B)) := by
  let common := rowArgs B p i
  let f := fun j => MV.cellBill (B i j)
  let val := fun k => c+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 61 62 ∨ D=MV.widthCellWrites) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,rowArgs,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := paidAccum 61 62 MV.rank 152 _ d (29+5*width B) val common MV.widthCellWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,rowArgs,matrixArgs,literals,MV.rank]) (by simp [common,rowArgs,matrixArgs,literals])
    (by simp [common,rowArgs,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j; rw [show val (j.val+1)=val j.val+MV.cellBill (B i j) by simp [val,LLL.sum_step,f,add_assoc]]
      exact paidMatrixCell B p hp i j (val j.val))
  simpa only [rowFee,val,LLL.sum_zero,add_zero,LLL.sum_full,f,common,MV.widthRowWrites,show (152 : R).val=152 from rfl] using run

private theorem paidRows {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let common := reg 67 3::matrixArgs B p
    PaidRule (MV.times 58 59 MV.rows (MV.times 61 62 MV.rank matrixCell)) (MV.cursors 58 59 ∪ MV.widthRowWrites)
      (scalar 152 (LLL.shape m d : ℤ)::common) [reg 152 (width B)] (SlideMeasure.cost m (rowFee d (width B))) := by
  intro common
  let f (i : Fin m) := ∑ j,cellBill (B i j)
  let val k := (LLL.shape m d : ℤ)+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 58 59 ∨ D=MV.widthRowWrites) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := paidAccum 58 59 MV.rows 152 _ m (rowFee d (width B)) val common MV.widthRowWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,matrixArgs,literals,MV.rows]) (by simp [common,matrixArgs,literals])
    (by simp [common,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro i; rw [show val (i.val+1)=val i.val+f i by simp [val,LLL.sum_step,add_assoc]]
      exact paidRow B p hp i (val i.val))
  have value : val m=(width B : ℤ) := by simpa [val,f] using (MV.width_formula B).symm
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,reg,show (152 : R).val=152 from rfl] using run

theorem paidMatrix {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    PaidRule MV.basisWidth Bank (matrixArgs B p) [reg 152 (width B)] (matrixFee m d (width B)) := by
  rw [show matrixFee m d (width B)=(9+5*m.size)+((9+5*d.size)+(6+(SlideMeasure.cost m (rowFee d (width B))+0))) by unfold matrixFee; omega]
  apply startPaid
  have h₁ : PaidRule (MV.bitLength 160 65) (SlideMeasure.bitsWrites 65) (reg 160 m::literals) [reg 65 m.size] (9+5*m.size) := paidBits 160 65 (m : ℤ)
  have h₂ : PaidRule (MV.bitLength 161 66) (SlideMeasure.bitsWrites 66) (reg 161 d::literals) [reg 66 d.size] (9+5*d.size) := paidBits 161 66 (d : ℤ)
  slide_digit_step advancePaid h₁
  slide_digit_step advancePaid h₂
  slide_digit_step advancePaid (SlideStraightCost.paid (shapeMeter m d) (show SlideStraightCost.price (Layered.block shapeOps)=some 6 from rfl))
  slide_digit_step advancePaid (paidRows B p hp)
  exact finishPaid (by slide_digit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
