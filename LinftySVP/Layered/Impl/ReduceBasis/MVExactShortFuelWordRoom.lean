import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelMoveBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

structure ShortWordRoom (m d W X : ℕ) : Prop where
  word : W ≤ X
  dot : 1+d*(2*W+1) ≤ X
  product : 1+d*(2*(W+W)+1) ≤ X
  gram : 2565*(m+d+2)^2*(W+2) ≤ X
  tidy : Kern4.passWords m d (4*W) ≤ X
  fee : 7+8*(5*W+2) ≤ X
  completion : 2*W+(1+d*(W+1))+2 ≤ X

theorem shortWordRoom {m d i j e} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (w : Window) (fit : (shortBudget₂ child D).fits w)
    (dim : i+j+2 ≤ m+d+2) (degree : e+17 ≤ 256) :
    ShortWordRoom i j ((m+d+2)^e*(width D+2)) (w.env 0).width := by
  let W := (m+d+2)^e*(width D+2)
  have power := (Nat.pow_le_pow_left dim 3).trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 8))
  have room : 8388608*(i+j+2)^3*(W+2) ≤ (w.env 0).width :=
    (Nat.mul_le_mul_right (W+2) (Nat.mul_le_mul_left 8388608 power)).trans (shortKernelRoom D large ad child w fit degree)
  change ShortWordRoom i j W _
  constructor <;> apply le_trans _ room <;> (try unfold Kern4.passWords) <;> ring_nf <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
