import LinftySVP.Layered.Impl.ReduceBasis.SlideAskPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallMeterDebit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
open Algorithm Structured Kit C5 MV SlideSteps SlideMemory
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

theorem overhead_le {m d} (B : Mat m d) (z : Coeff d) (W : ℕ) (budget : width B+zwidth z ≤ W) :
    overhead B z ≤ 300*(W+2)^3 := by
  let t := W+2
  have high : 2 ≤ t := by dsimp [t]; omega
  have height : m ≤ W := by unfold C5.width at budget; omega
  have rank : d ≤ W := by unfold C5.width at budget; omega
  have prod : m*d ≤ t^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by dsimp [t]; omega) (by dsimp [t]; omega)
  have cube : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : d ≤ t^3 := (show d ≤ t by dsimp [t]; omega).trans (Nat.le_self_pow (by decide) _)
  have small : 244 ≤ 31*t^3 := by have h := Nat.pow_le_pow_left high 3; norm_num at h; omega
  have bm := meter_polynomial (Meter.matrix 0 0 0 0 B)
  have cm := meter_polynomial (Meter.vector 0 0 0 z)
  change (3+(9+(1+(matrixFee m d (width B)+(3+0)))))+10 ≤ 100*(width B+2)^3 at bm
  change (3+(3+(3+(vectorFee d (zwidth z)+(3+0)))))+10 ≤ 100*(zwidth z+2)^3 at cm
  have bcap := Nat.pow_le_pow_left (show width B+2 ≤ t by dsimp [t]; omega) 3
  have zcap := Nat.pow_le_pow_left (show zwidth z+2 ≤ t by dsimp [t]; omega) 3
  change overhead B z ≤ 300*t^3
  unfold overhead prepareFee SlideQuery.overhead SlideMeasure.cost queryMeterFee SlideFrameCopy.copyFee
  omega

private theorem debitCap (W : ℕ) : 300*(W+2)^3 ≤ arithmeticFee W := by
  let t := W+2
  have lower := Nat.pow_le_pow_left (show 2 ≤ t by dsimp [t]; omega) 5
  calc 300*t^3 ≤ (64*t^5)*t^3 := Nat.mul_le_mul_right _ (by (norm_num at lower; omega))
       _ = 64*t^8 := by ring

/-- For shortVia the final query's wrapper is paid by the separately charged
post-query arithmetic. This is a disjoint reservation even for a provider that
consumes its full query.work on this input. -/
theorem short_split {m d} (o : Oracle) (B : Mat m d) (k : ℕ) :
    let r := C5.slide o B k
    let C := C5.applyChange B r.out
    let H := C5.block C 0 k
    let z := (o H).out
    let w := width B+width C+width H+width (FasterSVP.GDD26.intMatrixRat r.out)+zwidth z
    let extra := overhead H z
    extra ≤ arithmeticFee w ∧ r.work+((C5.query o H).work+extra)+(arithmeticFee w-extra)=(C5.shortVia o B k).work := by
  intro r C H z w extra
  have room := (overhead_le H z w (by dsimp [w]; omega)).trans (debitCap w)
  refine ⟨room,?_⟩
  have eq : (C5.shortVia o B k).work=r.work+((C5.query o H).work+arithmeticFee w) := by
    rw [C5.shortVia,work_bind]
    simp only [C5.ArithmeticProof.matRead]
    rw [work_bind,work_bind]
    change r.work+((C5.query o H).work+((C5.arithmetic w ()).work+0))=_
    have ar : (C5.arithmetic w ()).work=arithmeticFee w := by simp [C5.arithmetic,Run.work]
    rw [ar,Nat.add_zero]
  rw [eq]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideAsk
