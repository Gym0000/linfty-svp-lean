import LinftySVP.Layered.Impl.ReduceBasis.TopFillMeterCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing
open SlideMemory
set_option maxRecDepth 6000

theorem fillCellBillNonneg (q : ℚ) : 0 ≤ MV.cellBill q := by unfold MV.cellBill; positivity

theorem fillMatrixCellP (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (last : p+2*(m*d) ≤ w.hi) (i : Fin m) (j : Fin d) (c : ℤ)
    (nonneg : 0 ≤ c) (cap : c+MV.cellBill (B i j) ≤ (width B : ℤ))
    (wide : (width B).size ≤ (w.env 0).width)
    (words : bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width) :
    PRule w matrixCell MV.widthCellWrites (scalar 152 c::reg 61 j.val::rowArgs B p i)
      [scalar 152 (c+MV.cellBill (B i j))] (29+5*width B) := by
  let q := B i j
  apply fillFeeP (g := 29+5*width B) (f := 7+((9+5*q.num.natAbs.size)+((9+5*q.den.size)+(4+0))))
  · apply beginP
    slide_digit_step advanceP (fillMatrixReadP w B p hp last i j words)
    slide_digit_step advanceP (fillBitsP w 63 65 q.num (by omega) words.1)
    slide_digit_step advanceP (fillBitsP w 64 66 (q.den : ℤ) (by omega) words.2)
    slide_digit_step advanceP (fillMatrixDigitsP w q c (width B) (by omega) nonneg cap wide)
    exact finishP (by slide_digit_reads)
  · exact paidMatrixCell B p hp i j c

theorem fillMatrixRowP (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (last : p+2*(m*d) ≤ w.hi) (db : d<w.hi) (i : Fin m) (c : ℤ)
    (nonneg : 0 ≤ c) (cap : c+∑ j, MV.cellBill (B i j) ≤ (width B : ℤ))
    (wide : (width B).size ≤ (w.env 0).width)
    (words : ∀ j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width) :
    PRule w (MV.times 61 62 MV.rank matrixCell) MV.widthRowWrites (scalar 152 c::rowArgs B p i)
      [scalar 152 (c+∑ j, MV.cellBill (B i j))] (rowFee d (width B)) := by
  let common := rowArgs B p i
  let f := fun j => MV.cellBill (B i j)
  let val := fun k => c+LLL.prefSum f k
  have safe {D : Finset ℕ} (eq : D=MV.cursors 61 62 ∨ D=MV.widthCellWrites) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,rowArgs,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := fillAccumP w 61 62 MV.rank 152 _ d (29+5*width B) val common MV.widthCellWrites
    (by omega) db (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,rowArgs,matrixArgs,literals,MV.rank]) (by simp [common,rowArgs,matrixArgs,literals])
    (by simp [common,rowArgs,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j
      have step : val (j.val+1)=val j.val+MV.cellBill (B i j) := by simp [val,LLL.sum_step,f,add_assoc]
      rw [step]
      apply fillMatrixCellP w B p hp last i j (val j.val) _ _ wide (words j)
      · exact add_nonneg nonneg (fillPrefixNonneg f (fun k => fillCellBillNonneg _) _)
      · rw [←step]
        have le := fillPrefixLe f (fun k => fillCellBillNonneg _) (j.val+1)
        dsimp [val]; dsimp [f] at le; linarith)
  simpa only [rowFee,val,LLL.sum_zero,add_zero,LLL.sum_full,f,common,MV.widthRowWrites,
    show (152 : R).val=152 from rfl] using run

theorem fillMatrixRowsP (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (last : p+2*(m*d) ≤ w.hi) (mb : m<w.hi) (db : d<w.hi)
    (wide : (width B).size ≤ (w.env 0).width)
    (words : ∀ i j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width) :
    PRule w (MV.times 58 59 MV.rows (MV.times 61 62 MV.rank matrixCell)) (MV.cursors 58 59 ∪ MV.widthRowWrites)
      (scalar 152 (LLL.shape m d : ℤ)::reg 67 3::matrixArgs B p)
      [reg 152 (width B)] (SlideMeasure.cost m (rowFee d (width B))) := by
  let common := reg 67 3::matrixArgs B p
  let f (i : Fin m) := ∑ j,cellBill (B i j)
  let val k := (LLL.shape m d : ℤ)+LLL.prefSum f k
  have pos (i) : 0 ≤ f i := Finset.sum_nonneg (fun j _ => fillCellBillNonneg _)
  have safe {D : Finset ℕ} (eq : D=MV.cursors 58 59 ∨ D=MV.widthRowWrites) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,matrixArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide) | (apply park_plane; intro _ _ _; slide_digit_bounds)
  have run := fillAccumP w 58 59 MV.rows 152 _ m (rowFee d (width B)) val common MV.widthRowWrites
    (by omega) mb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,matrixArgs,literals,MV.rows]) (by simp [common,matrixArgs,literals])
    (by simp [common,matrixArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro i
      have step : val (i.val+1)=val i.val+f i := by simp [val,LLL.sum_step,add_assoc]
      rw [step]
      apply fillMatrixRowP w B p hp last db i (val i.val) _ _ wide (words i)
      · exact add_nonneg (by positivity) (fillPrefixNonneg f pos _)
      · change val i.val+f i ≤ _
        rw [←step,MV.width_formula]
        have le := fillPrefixLe f pos (i.val+1)
        dsimp [val]; dsimp [f] at le; linarith)
  have value : val m=(width B : ℤ) := by simpa [val,f] using (MV.width_formula B).symm
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,common,reg,show (152 : R).val=152 from rfl] using run

theorem fillMatrixMeterP (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (last : p+2*(m*d) ≤ w.hi) (mb : m<w.hi) (db : d<w.hi)
    (wide : (width B).size ≤ (w.env 0).width)
    (words : ∀ i j, bits (B i j).num ≤ (w.env 0).width ∧ bits ((B i j).den : ℤ) ≤ (w.env 0).width) :
    PRule w MV.basisWidth MV.widthWrites
      [reg 44 0,reg 45 1,reg 46 2,reg 160 m,reg 161 d,reg 164 p,reg 162 (2*d),basis p B]
      [reg 152 (width B)] (matrixFee m d (width B)) := by
  have shape : LLL.shape m d ≤ width B := by
    have e := MV.width_formula B
    have z : 0 ≤ ∑ i, ∑ j, cellBill (B i j) := Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => fillCellBillNonneg _))
    omega
  rw [show matrixFee m d (width B)=(9+5*m.size)+((9+5*d.size)+(6+(SlideMeasure.cost m (rowFee d (width B))+0)))
    by unfold matrixFee; omega]
  apply beginP
  have bm : PRule w (MV.bitLength 160 65) (SlideMeasure.bitsWrites 65)
      [reg 160 m,reg 44 0,reg 45 1,reg 46 2] [reg 65 m.size] (9+5*m.size) :=
    fillBitsP w 160 65 (m : ℤ) (by omega) (bitsBelow mb)
  slide_digit_step advanceP bm
  have bd : PRule w (MV.bitLength 161 66) (SlideMeasure.bitsWrites 66)
      [reg 161 d,reg 44 0,reg 45 1,reg 46 2] [reg 66 d.size] (9+5*d.size) :=
    fillBitsP w 161 66 (d : ℤ) (by omega) (bitsBelow db)
  slide_digit_step advanceP bd
  slide_digit_step advanceP (fillShapeP w m d (width B) (by omega) shape wide)
  slide_digit_step advanceP (fillMatrixRowsP w B p hp last mb db wide words)
  exact finishP (by slide_digit_reads)

theorem fillVectorCellP (w : Window) {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (last : p+d ≤ w.hi)
    (j : Fin d) (c : ℤ) (nonneg : 0 ≤ c) (cap : c+(z j).natAbs.size+1 ≤ (zwidth z : ℤ))
    (wide : (zwidth z).size ≤ (w.env 0).width) (words : bits (z j) ≤ (w.env 0).width) :
    PRule w vectorCell SlideMemory.vecTemps (scalar 139 c::reg 61 j.val::vectorArgs p z)
      [scalar 139 (c+(z j).natAbs.size+1)] (15+5*zwidth z) := by
  refine PFrag.fee (f := 4+((9+5*(z j).natAbs.size)+(2+0))) ?_
    (by have h := digit_le_width z j; omega)
  apply beginP
  slide_digit_step advanceP (fillVectorReadP w z p hp last j words)
  slide_digit_step advanceP (fillBitsP w 63 65 (z j) (by omega) words)
  slide_digit_step advanceP (fillVectorDigitP w (z j) c (zwidth z) (by omega) nonneg cap wide)
  exact finishP (by slide_digit_reads)

theorem fillVectorLoopP (w : Window) {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (last : p+d ≤ w.hi)
    (wide : (zwidth z).size ≤ (w.env 0).width) (words : ∀ j, bits (z j) ≤ (w.env 0).width) :
    PRule w (MV.times 61 62 MV.rank vectorCell) (MV.cursors 61 62 ∪ SlideMemory.vecTemps)
      (scalar 139 1::vectorArgs p z) [reg 139 (zwidth z)] (SlideMeasure.cost d (15+5*zwidth z)) := by
  let common := vectorArgs p z
  let f (i : Fin d) : ℤ := (z i).natAbs.size+1
  let val k : ℤ := 1+LLL.prefSum f k
  have pos (i) : 0 ≤ f i := by dsimp [f]; positivity
  have safe {D : Finset ℕ} (eq : D=MV.cursors 61 62 ∨ D=SlideMemory.vecTemps) : Safe D common := by
    rcases eq with rfl|rfl
    all_goals simp only [common,vectorArgs,literals,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    all_goals repeat' apply And.intro
    all_goals first | (apply (park_scalar ..).mpr; decide)
                    | (apply parkCoeff; intro i lo hi; simp [MV.cursors,SlideMemory.vecTemps,show ctl=256 from rfl]; omega)
  have run := fillAccumP w 61 62 MV.rank 139 _ d (15+5*zwidth z) val common SlideMemory.vecTemps (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [common,vectorArgs,literals,MV.rank]) (by simp [common,vectorArgs,literals])
    (by simp [common,vectorArgs,literals]) (safe (Or.inl rfl)) (safe (Or.inr rfl)) (by
      intro j
      have step : val (j.val+1)=val j.val+(z j).natAbs.size+1 := by simp [val,LLL.sum_step,f,add_assoc]
      rw [step]
      apply fillVectorCellP w z p hp last j (val j.val) _ _ wide (words j)
      · exact add_nonneg (by norm_num) (fillPrefixNonneg f pos _)
      · rw [←step]
        have cap := add_le_add_left (fillPrefixLe f pos (j.val+1)) 1
        simpa [val,f,zwidth] using cap)
  have value : val d=(zwidth z : ℤ) := by simp [val,f,zwidth]
  rw [value] at run
  simpa only [val,LLL.sum_zero,add_zero,common,reg,show (139 : R).val=139 from rfl] using run

theorem fillVectorMeterP (w : Window) {d} (z : Coeff d) (p : ℕ) (hp : 257<p) (last : p+d ≤ w.hi)
    (wide : (zwidth z).size ≤ (w.env 0).width) (words : ∀ j, bits (z j) ≤ (w.env 0).width) :
    PRule w (MV.coeffWidth 170 139) (insert 139 (MV.locals 67))
      [reg 44 0,reg 45 1,reg 46 2,reg 161 d,reg 170 p,SlideMemory.coeff p z]
      [reg 139 (zwidth z)] (vectorFee d (zwidth z)) := by
  rw [show vectorFee d (zwidth z)=1+(SlideMeasure.cost d (15+5*zwidth z)+0) by simp [vectorFee]]
  apply beginP
  have begin : PRule w (op (.const 139 1)) {139} [] [scalar 139 1] 1 :=
    constP w 139 1 (by omega) (by omega)
  slide_digit_step advanceP begin
  slide_digit_step advanceP (fillVectorLoopP w z p hp last wide words)
  exact finishP (by slide_digit_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
