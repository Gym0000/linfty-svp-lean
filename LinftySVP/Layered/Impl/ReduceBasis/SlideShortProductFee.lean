import LinftySVP.Layered.Impl.ReduceBasis.SlideApplyFrameCharge
import LinftySVP.Layered.Impl.ReduceBasis.SlideFundedTrajectory
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)

theorem applyFee_polynomial {m d X W : ℕ} (hm : m≤W) (hd : d≤W) (hw : X≤W) :
    applyFee m d X ≤ 500*(W+2)^4 := by
  calc applyFee m d X ≤ applyFee W W W := by
         unfold applyFee SlideFrameCopy.copyFee SlideApply.productFee SlideArrayCost.dotFee
         gcongr
       _ ≤ _ := by
         unfold applyFee SlideFrameCopy.copyFee SlideApply.productFee SlideArrayCost.dotFee
         nlinarith [Nat.zero_le (W^2),Nat.zero_le (W^3),Nat.zero_le (W^4)]

def productAllowance {m d} (o : Oracle) (B : Mat m d) (k : ℕ) :=
  applyFee m d (width B+width (intMatrixRat (C5.slide o B k).out))

theorem productFunded {m d k qs} (o : Oracle) (B : Mat m d) (l : Layout m d k qs) :
    SlideBudget.actual (productPath l B (C5.slide o B k).out) ≤ productAllowance o B k :=
  (SlideBudget.paid_iff _ _).mp (paidApplyFrame l.multiply 0 1 2 18 19 (by decide) (by decide) (by decide) (by decide)
    (by decide) B (C5.slide o B k).out)

/-- Pay the whole final basis multiplication (both layouts and three copies),
the opaque V2 advance, ask/Head/width metering, and all 249 frame instructions.
At least one quarter of the final arithmetic debit is available afterwards. -/
theorem finalReserve {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls) :
    let w := measure o B k
    let H := projected o B k
    SlideOracleV2.extra H+(249+suffixCost o B l)+productAllowance o B k+16*(w+2)^8 ≤ arithmeticFee w := by
  intro w H
  let t := w+2
  have positive (n r : ℕ) (A : Mat n r) : 1≤width A := by unfold C5.width; omega
  have rank : d ≤ w := by dsimp [w,measure,C5.width]; omega
  have rows : m ≤ w := by dsimp [w,measure,C5.width]; omega
  have hi : 4≤t := by have x := positive _ _ B; have y := positive _ _ H; dsimp only [t,w,measure,H] at *; omega
  have input : width B+width (intMatrixRat (C5.slide o B k).out)≤w := by dsimp only [w,measure]; omega
  have mul : productAllowance o B k ≤ 500*t^4 := applyFee_polynomial rows rank input
  have hw : width H+zwidth (o H).out ≤ w := by dsimp only [w,measure,H]; omega
  have adv : SlideOracleV2.extra H ≤ 32*t^8 := by
    rw [SlideOracleV2.extra_eq]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [t]; omega) _)
  have ask := SlideAsk.overhead_le H (o H).out w hw
  change SlideAsk.overhead H (o H).out ≤ 300*t^3 at ask
  have mats := listCost (meters l o B) w (by
    intro x hx
    rw [show w=((meters l o B).map Meter.amount).sum from (measured l o B).symm]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) x.amount (List.mem_map_of_mem hx))
  change ((meters l o B).map Meter.timeBound).sum ≤ 5*(100*t^3) at mats
  have sq : d*d ≤ t*t := Nat.mul_le_mul (by dsimp [t]; omega) (by dsimp [t]; omega)
  have linear : d ≤ t^2 := (show d≤t by dsimp [t]; omega).trans (Nat.le_self_pow (by decide) _)
  have sq_le := Nat.pow_le_pow_right (show 1≤t by omega) (by decide : 2≤4)
  have cube := Nat.pow_le_pow_right (show 1≤t by omega) (by decide : 3≤4)
  have head : 15+SlideHead.stepFee d ≤ 52*t^4 := by unfold SlideHead.stepFee; nlinarith [Nat.one_le_pow 4 t (by omega)]
  have lit : 282 ≤ 10*t^4 := by have c := Nat.pow_le_pow_left hi 4; norm_num at c; omega
  have coeff : 1500 ≤ 16*t^4 := by have c := Nat.pow_le_pow_left hi 4; norm_num at c; omega
  have pool : 1500*t^4 ≤ 16*t^8 := calc
    _ ≤ (16*t^4)*t^4 := Nat.mul_le_mul_right _ coeff
    _ = _ := by ring
  change SlideOracleV2.extra H+(249+(SlideAsk.overhead H (o H).out+
    (4+(((meters l o B).map Meter.timeBound).sum+29))+(15+SlideHead.stepFee d)))+productAllowance o B k+16*t^8 ≤ 64*t^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
