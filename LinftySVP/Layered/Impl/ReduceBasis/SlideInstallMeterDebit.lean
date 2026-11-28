import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured C5 MV

theorem meter_polynomial (x : Meter) : x.timeBound ≤ 100*(x.amount+2)^3 := by
  cases x with
  | @matrix m d ms ds ps p B =>
    let W := width B
    have dm : m ≤ W := by dsimp [W,C5.width]; omega
    have dd : d ≤ W := by dsimp [W,C5.width]; omega
    have bm : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    have bd : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
    have inner : (5+(29+5*W))*d ≤ (34+5*W)*W := Nat.mul_le_mul (by omega) dd
    have outside : (5+(5+(5+(29+5*W))*d))*m ≤ (10+(34+5*W)*W)*W := Nat.mul_le_mul (by omega) dm
    change (3+(9+(1+(matrixFee m d W+(3+0)))))+10 ≤ 100*(W+2)^3
    unfold matrixFee rowFee SlideMeasure.cost
    calc _ ≤ 55+10*W+(10+(34+5*W)*W)*W := by omega
         _ ≤ _ := by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]
  | @vector d ds ps p z =>
    let W := zwidth z
    have rank : d ≤ W := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (f := fun _ => 1)
        (g := fun i => (z i).natAbs.size+1) (fun _ _ => Nat.le_add_left ..)
      simpa [W,zwidth] using h.trans (Nat.le_add_left _ 1)
    have bd := Nat.mul_le_mul_left (5+(15+5*W)) rank
    change (3+(3+(3+(vectorFee d W+(3+0)))))+10 ≤ 100*(W+2)^3
    unfold vectorFee SlideMeasure.cost
    calc _ ≤ 40+(5+(15+5*W))*W := by omega
         _ ≤ _ := by nlinarith [Nat.zero_le (W^3),Nat.zero_le (W^2)]

theorem listCost (xs : List Meter) (W : ℕ) (h : ∀ x∈xs, x.amount ≤ W) :
    (xs.map Meter.timeBound).sum ≤ xs.length*(100*(W+2)^3) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have self := (meter_polynomial x).trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.add_le_add_right (h x (by simp)) 2) 3))
    let price := 100*(W+2)^3
    change x.timeBound+(xs.map Meter.timeBound).sum ≤ (xs.length+1)*price
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add self (ih (fun y hy => h y (by simp [hy])))).trans_eq (Nat.add_comm ..)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Journal Known Meter)
open private meterRoom from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallUniversal

def meterFee {m d} (a : SlidePort.Args m d) (fp : ℕ) := 4+(((meters a fp).map Meter.timeBound).sum+29)

theorem paidMeter {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    Paid meterText (SlideMemory.feeWrites fp) (Known (projected a fp)) (afterMeter a fp).At (meterFee a fp) := by
  obtain ⟨hi,space⟩ := meterRoom a fp hp
  have paid := SlideMemory.paidFee (meters a fp) fp 0 0 hp hi space
  dsimp only at paid
  rw [meters_sum,Nat.zero_add,Nat.zero_max] at paid
  let entry := Journal.entry (projected a fp)
  apply keepPaid paid (fun _ h => h)
  · intro u h
    exact Journal.read (j := entry) (fun _ hx => SlideMemory.known_of_mem h hx) (by slide_read_sources)
  · intro u v h fr out
    exact Journal.record (j := entry) (fun _ hx => SlideMemory.known_of_mem h hx) fr out

theorem meterFee_le {m d} (a : SlidePort.Args m d) (fp : ℕ) : meterFee a fp ≤ 33+500*(measureArg a+2)^3 := by
  have total := SlideMemory.listCost (meters a fp) (measureArg a) (by
    intro x hx
    rw [←meters_sum a fp]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) x.amount (List.mem_map_of_mem hx))
  have count : (meters a fp).length=5 := rfl
  rw [count] at total; unfold meterFee; omega

/-- A separate residual remains after paying for both the actual metering
pass and the completion/transpose prefix from the single initial debit. -/
theorem prefix_meter_reserve {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    denseFee a.coeff+meterFee a fp+300*(measureArg a+2)^3 ≤ debit a.basis a.coeff := by
  let Z := zwidth a.coeff
  let v := Z+2
  let t := measureArg a+2
  have rank : d ≤ Z := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (f := fun _ => 1)
      (g := fun i => (a.coeff i).natAbs.size+1) (fun _ _ => Nat.le_add_left ..)
    simpa [Z,zwidth] using h.trans (Nat.le_add_left _ 1)
  have pos : 0 < width a.basis := by unfold C5.width; omega
  have apart : v+1 ≤ t := by dsimp [v,Z,t,measureArg]; omega
  have two : 2 ≤ t := by dsimp [t]; omega
  have controls : setupFee+SlideTransfer.frameFee true d d ≤ 64*t^2 := by
    calc setupFee+SlideTransfer.frameFee true d d ≤ 64*(d+3)^2 := by
           rw [show setupFee=204 from by decide]
           simp only [SlideTransfer.frameFee,SlideTransfer.tableFee,SlideTransfer.cellFee,ite_true]; nlinarith
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show d+3 ≤ t by dsimp [v] at apart; omega) _)
  have money := Completion.stepBound_le_fee a.coeff
  change Completion.stepBound d (Completion.magnitude a.coeff).size ≤ 64*v^8 at money
  have measure := meterFee_le a fp
  change meterFee a fp ≤ 33+500*t^3 at measure
  have square : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have unit : 1 ≤ t^3 := Nat.one_le_pow _ _ (by omega)
  have coef : 900 ≤ 64*t^4 := by have h := Nat.pow_le_pow_left two 4; norm_num at h; omega
  have enough : 900*t^3 ≤ 64*t^7 := by
    calc 900*t^3 ≤ (64*t^4)*t^3 := Nat.mul_le_mul_right _ coef
         _ = _ := by ring
  have grow : v^8+t^7 ≤ t^8 := by
    calc v^8+t^7 = v*v^7+t^7 := by ring
         _ ≤ v*t^7+t^7 := Nat.add_le_add_right (Nat.mul_le_mul_left v (Nat.pow_le_pow_left (by omega) 7)) _
         _ = (v+1)*t^7 := by ring
         _ ≤ t*t^7 := Nat.mul_le_mul_right _ apart
         _ = t^8 := by ring
  change setupFee+Completion.stepBound d (Completion.magnitude a.coeff).size+SlideTransfer.frameFee true d d+meterFee a fp+300*t^3 ≤ 64*t^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
