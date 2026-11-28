import LinftySVP.Layered.Impl.ReduceBasis.Kern4LLL
import LinftySVP.Layered.Impl.ReduceBasis.Kern4Visit
import LinftySVP.Layered.Impl.ReduceBasis.Kern3ConditionBank
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveKernels

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Preprocessing FasterSVP.GDD26
open MV.Exact

/-- A full-rank caller supplies just the physical arena end and a width-linear
word allowance. This includes the complete zero-column execution. -/
theorem lllRegsP_linear (w : Window) {m d} (B : Mat m d) (p : ℕ) (hp : 257 < p) (rank : FullColRank B)
    (room : Kern3.addressTop p m d ≤ w.hi) (wide : kernelWords m d (width B) ≤ (w.env 0).width) :
    Kern3.ArrayRule w p B := by
  have start := startWidths₃_linear B rank room (window_bits w) (le_trans (by unfold kernelWords; ring_nf; omega) wide)
  exact lllRegsP_any₃ w B p hp (SlideLLL.numerical hp B rank) start (visitBounds₂_linear B rank wide)

/-- The kernel uses at most 2^23 times the eighth dimension power. -/
theorem kernelWords_le_reserveWords (m d W : ℕ) : kernelWords m d W ≤ reserveWords m d W := by
  let x := m+d+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have const : 8388608 ≤ x^23 := Nat.pow_le_pow_left hx 23
  calc
    _ ≤ (x^23*x^8)*(W+2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ const)
    _ = x^31*(W+2) := by rw [←pow_add]
    _ ≤ x^304*(W+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
