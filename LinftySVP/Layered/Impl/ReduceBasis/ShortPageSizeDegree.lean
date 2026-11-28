import LinftySVP.Layered.Impl.ReduceBasis.ShortPageNested
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSuffixWidths

/-! Child reservations with separate dimension and matrix-width factors.
The 256th root contributes only a factor of two in the original input scale. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing

theorem reservation_polynomial {x m d W e : ℕ} (hx : 2 ≤ x) (hm : m ≤ x)
    (hd : d ≤ x) (hw : W ≤ x^e) (ep : 1 ≤ e) (C u v : ℕ) :
    C*(m+d+2)^u*(W+2)^v ≤ x^(C.size+3*u+(e+1)*v) := by
  have dim : m+d+2 ≤ x^3 := by c5_matrix_bound hx
  have two : 2 ≤ x^e := hx.trans (Nat.le_self_pow (by omega) _)
  have word : W+2 ≤ x^(e+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add hw two).trans (by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ hx)
  have fac := Nat.mul_le_mul (C5.Widths.literal hx C) (Nat.pow_le_pow_left dim u)
  calc
    _ ≤ x^C.size*(x^3)^u*(x^(e+1))^v := Nat.mul_le_mul fac (Nat.pow_le_pow_left word v)
    _ = _ := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
