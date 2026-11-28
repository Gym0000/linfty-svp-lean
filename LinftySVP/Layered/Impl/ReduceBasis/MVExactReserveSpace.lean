import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveWidths
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPageV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

/-- A bound on the temporary workspace of one visit. Its absolute origin
is supplied by the cursor of that occurrence. -/
def reserveSlice (m d W : ℕ) := 3^d * ((m+d+2)^40 * (W+2))

theorem reserve_slice_total (m d W : ℕ) :
    16*(d+2)*reserveSlice m d W ≤ reserveCells m d W := by
  let x := m+d+2
  have many : 16*(d+2) ≤ x^88 :=
    calc
      16*(d+2) ≤ x^4*x := Nat.mul_le_mul ((Nat.pow_le_pow_left (by (dsimp [x]; omega)) 4 : 2^4≤x^4)) (by (dsimp [x]; omega))
      _ = x^5 := (pow_succ x 4).symm
      _ ≤ x^88 := Nat.pow_le_pow_right (by omega) (by decide)
  change 16*(d+2)*(3^d*(x^40*(W+2))) ≤ 3^d*(x^128*(W+2))
  calc
    _ ≤ x^88*(3^d*(x^40*(W+2))) := Nat.mul_le_mul_right _ many
    _ = _ := by
      rw [Nat.mul_left_comm (x^88) (3^d), ← Nat.mul_assoc (x^88) (x^40), ← pow_add x 88 40]

theorem reserve_local_cells (m d W : ℕ) :
    1024*(m+d+2)^4 ≤ reserveSlice m d W := by
  let x := m+d+2
  have c : 1024≤x^36 := (by decide : 1024≤2^36).trans (Nat.pow_le_pow_left (by (dsimp [x]; omega)) _)
  calc
    1024*x^4 ≤ x^36*x^4 := Nat.mul_le_mul_right _ c
    _ = x^40 := (pow_add x 36 4).symm
    _ ≤ x^40*(W+2) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ 3^d*(x^40*(W+2)) := Nat.le_mul_of_pos_left _ (by positivity)

/-- The dense basic arena, measured from the original basic packet. -/
theorem reserve_basic_cells {r d} (m W : ℕ) (hr : r≤d) :
    64*2^r*(m+r+2)^2 ≤ reserveSlice m d W := by
  let x := m+d+2
  have exp : 2^r≤3^d := (Nat.pow_le_pow_left (by decide : 2≤3) r).trans (Nat.pow_le_pow_right (by decide) hr)
  have c : 64≤x^38 := (by decide : 64≤2^38).trans (Nat.pow_le_pow_left (by (dsimp [x]; omega)) _)
  calc
    _ ≤ x^38*3^d*x^2 := Nat.mul_le_mul (Nat.mul_le_mul c exp) (Nat.pow_le_pow_left (by (dsimp [x]; omega)) 2)
    _ = 3^d*x^40 := by
      rw [Nat.mul_comm (x^38) (3^d), Nat.mul_assoc (3^d) (x^38), ← pow_add x 38 2]
    _ ≤ 3^d*(x^40*(W+2)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))

theorem reserve_short_cells {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (j : ℕ) :
    shortCells m (d-j) (width (visitDual B j)) ≤ reserveSlice m d (width B) := by
  let x := m+d+2
  have c : 1152≤x^21 := (by decide : 1152≤2^21).trans (Nat.pow_le_pow_left (by (dsimp [x]; omega)) _)
  apply (shortPolynomial.spaceLaw m (d-j) (width (visitDual B j))).trans
  change 3^(d-j)*(1152*(m+(d-j)+2)^3*(width (visitDual B j)+2)^1) ≤ _
  rw [pow_one]
  calc
    _ ≤ 3^d*(x^21*x^3*(x^16*(width B+2))) := by
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
        (Nat.mul_le_mul (Nat.mul_le_mul c (Nat.pow_le_pow_left (by (dsimp [x]; omega)) 3)) (reserve_dual_width B ad j))
    _ = 3^d*(x^40*(width B+2)) := by
      rw [← Nat.mul_assoc (x^21*x^3) (x^16), ← pow_add x 21 3, ← pow_add x (21+3) 16]

theorem reserve_planes (cur m d r W : ℕ) (hr : r≤d) :
    (iterationPlanes cur m d r).stop ≤ cur + reserveSlice m d W := by
  apply le_trans _ (Nat.add_le_add_left (reserve_local_cells m d W) cur)
  calc
    _ ≤ (iterationPlanes cur m d d).stop := by dsimp [iterationPlanes]; gcongr
    _ ≤ _ := by dsimp [iterationPlanes]; ring_nf; omega

theorem reserve_ask (cur m d r W : ℕ) (hr : r≤d) :
    askWork cur m r ≤ cur + reserveSlice m d W := by
  apply le_trans _ (Nat.add_le_add_left (reserve_local_cells m d W) cur)
  calc
    _ ≤ askWork cur m d := by unfold askWork; gcongr
    _ ≤ _ := by unfold askWork; ring_nf; omega

theorem reserve_start (p m d W : ℕ) :
    firstScratch (p+2*m*d) d ≤ p + reserveSlice m d W := by
  apply le_trans _ (Nat.add_le_add_left (reserve_local_cells m d W) p)
  unfold firstScratch
  ring_nf
  omega

theorem reserve_lll (p m d r W : ℕ) (hr : r≤d) :
    LLL.limit p m r ≤ p + reserveSlice m d W := by
  apply (SlideInstall.lllEnd (n := m+d) p (by omega : m ≤ m+d) (by omega : r ≤ m+d)).trans (Nat.add_le_add_left _ p)
  apply le_trans _ (reserve_local_cells m d W)
  ring_nf
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
