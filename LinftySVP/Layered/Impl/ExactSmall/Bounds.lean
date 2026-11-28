import LinftySVP.Layered.Impl.ExactSmall.Resources
import LinftySVP.Layered.Impl.ExactSmall.Kernel

/-! The reserved physical table uses one integer per reduced entry. The
width and operation bounds below specialize the explicit C5 estimate to
the frozen window and the single C14 run. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm C5 FasterSVP.GDD26 Preprocessing
open private C5.lllFuelBound C5.lll_fuel_bound C5.ColumnBound C5.input_columns C5.lll_loop_budget
  C5.changesSize C5.productSize C5.inverseSize C5.coordinateSize C5.basisSize
  from LinftySVP.Layered.Proofs.C5.Cost
open private C5.ArithmeticProof.initial_basis C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C14.work_bind C14.work_arithmetic from LinftySVP.Layered.Proofs.C14.Cost

abbrev reduced {n} (B : Mat n n) := applyChange B (lll B).out
def prepareSteps (n : ℕ) := 20*n*n+18

theorem reduced_width (a : Input) : C5.width (reduced a.B) ≤ 10^12*(C5.width a.B+1)^16 := by
  let s := C5.width a.B
  let f := 4*((lllPotential (denominator a.B) a.B).num.natAbs.size+1)
  let b := 2*s+C5.lllFuelBound s*(s+1)
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero a.valid.2
  have dim : a.n ≤ s := by dsimp only [s,C5.width]; omega
  have start : C5.ColumnBound (applyChange a.B 1) (2*s) := by
    rw [C5.ArithmeticProof.initial_basis]; exact C5.input_columns a.B s le_rfl
  obtain ⟨_,_,_,out⟩ := C5.lll_loop_budget a.B rank s b le_rfl f _ 1 (by simp) start
    (Nat.add_le_add_left (Nat.mul_le_mul (C5.lll_fuel_bound a.B rank) (by omega)) _)
  change C5.width (reduced a.B)+C5.width _ ≤ C5.changesSize s b at out
  apply (Nat.le_add_right _ _).trans (out.trans ?_)
  change C5.changesSize s b ≤ 10^12*(s+1)^16
  unfold b C5.changesSize C5.lllFuelBound C5.coordinateSize C5.basisSize C5.inverseSize C5.productSize
  ring_nf
  omega

theorem capacity_size {n} (A : Mat n n) :
    (capacity A).size = 2*size A + (C14.count n).size + n.size + 5 := by
  simp only [capacity,Nat.size_pow]

theorem envelope_width (a : Input) :
    (capacity (reduced a.B)).size ≤ payloadBits a := by
  let X := a.n+a.S+2
  have xx : 1 ≤ X := by dsimp [X]; omega
  have dim : a.n+2 ≤ X := by dsimp [X]; omega
  have w : C5.width a.B+1 ≤ 2*X := by change a.n+a.n+a.S+1+1 ≤ 2*(a.n+a.S+2); omega
  have red := (reduced_width a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 16))
  have sz : size (reduced a.B) ≤ C5.width (reduced a.B) := by unfold C5.width; omega
  have ctr := (dimensionCounter_width a.n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim 3))
  have nval := Implementation.MatrixParsing.addressBits_le_value a.n
  change a.n.size ≤ a.n at nval
  have p3 : X^3 ≤ X^16 := Nat.pow_le_pow_right xx (by decide)
  have p1 : X ≤ X^16 := Nat.le_self_pow (by decide) X
  have p16 : X^16 ≤ X^256 := Nat.pow_le_pow_right xx (by decide)
  have one : 1 ≤ X^16 := Nat.one_le_pow _ _ xx
  rw [Nat.mul_pow] at red
  norm_num1 at red
  rw [capacity_size]
  have budget : 2*size (reduced a.B)+(C14.count a.n).size+a.n.size+5 ≤ 10^20*X^256 := by omega
  exact budget.trans (show 10^20*X^256 ≤ payloadBits a by unfold payloadBits; exact Nat.le_add_left ..)

theorem count_size_le_capacity {n} (A : Mat n n) : (C14.count n).size ≤ (capacity A).size := by
  rw [capacity_size]; omega

theorem table_room (a : Input) (w : Window) (sizedCall : sized w a 2 (Model.wordsB a.B)) :
    w.ptr+(Model.wordsB a.B).length+1+a.n*a.n ≤ w.hi := by
  have h := sizedCall.1
  have bound := packet_capacity a.n a.S
  unfold packetPadding at bound
  omega

private theorem setup_paid {n} (B : Mat n n) :
    prepareSteps n + Enumerate.setupSteps n + 2 ≤ arithmeticFee
      (C5.width B + C5.width (intMatrixRat (lll B).out) + C5.width (reduced B) + (C14.count n).size + 1) := by
  have lower : prepareSteps n + Enumerate.setupSteps n + 2 ≤ 64*(n+2)^2 := by
    unfold prepareSteps Enumerate.setupSteps; nlinarith
  apply lower.trans
  unfold arithmeticFee
  apply Nat.mul_le_mul_left
  have dim : n ≤ C5.width B := by unfold C5.width; omega
  exact (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by decide))

private theorem finish_paid {n} (A : Mat n n) (c : C14.Code n) :
    Kernel.emitSteps n (capacity A) ≤ (C14.finish A c).work := by
  let z := C5.width A + (C14.count n).size
  have dim : n ≤ z := by dsimp [z,C5.width]; omega
  have sz : size A ≤ C5.width A := by unfold C5.width; omega
  have nsz : n.size ≤ n := Implementation.MatrixParsing.addressBits_le_value n
  have cap : (capacity A).size ≤ 3*z+5 := by rw [capacity_size]; dsimp [z]; omega
  have sub : Kernel.emitSteps n (capacity A) ≤ 4+(11*z+40+30*(3*z+5))*z+3+5 := by
    unfold Kernel.emitSteps; gcongr
  have low := sub.trans (show 4+(11*z+40+30*(3*z+5))*z+3+5 ≤ 64*(z+2)^3 by nlinarith)
  apply low.trans
  unfold C14.finish
  rw [C14.work_arithmetic]
  unfold arithmeticFee
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_left (show z+2 ≤ C5.width A+(C14.count n).size+(C14.sample A c).words+1+2 by dsimp [z]; omega) 3).trans
  exact Nat.pow_le_pow_right (by omega) (by decide)

/-- Accounting identity used by installation. The LLL budget, matrix
preparation, all visits, and normalization are paid from the selected run. -/
theorem physical_paid {n} (B : Mat n n) :
    (lll B).work + prepareSteps n + Enumerate.steps n + Kernel.emitSteps n (capacity (reduced B)) ≤
      (C14.runSmall B).work := by
  let A := reduced B
  let seed := C14.seed n
  let scan := C14.scan A (C14.count n) le_rfl seed
  have visit := scan_paid A (C14.count n) le_rfl (pure seed)
  change 0+Enumerate.probeSteps n*C14.count n+1 ≤ scan.work at visit
  have setup := setup_paid B
  have done := finish_paid A scan.out
  unfold C14.runSmall
  simp only [C14.work_bind,C14.work_arithmetic,C5.ArithmeticProof.matRead]
  change _ ≤ (lll B).work + (arithmeticFee (C5.width B + C5.width (intMatrixRat (lll B).out) +
    C5.width A + (C14.count n).size + 1) + (scan.work + (C14.finish A scan.out).work))
  change prepareSteps n + Enumerate.setupSteps n + 2 ≤ arithmeticFee (C5.width B +
    C5.width (intMatrixRat (lll B).out) + C5.width A + (C14.count n).size+1) at setup
  change (lll B).work + prepareSteps n + (Enumerate.setupSteps n + Enumerate.probeSteps n*C14.count n+3) +
    Kernel.emitSteps n (capacity A) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ExactSmall
