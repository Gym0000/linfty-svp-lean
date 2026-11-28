import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelGeometry
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

def shortBudget₂ {m d} (child : ℕ) (D : Mat m d) : Budget :=
  let top := child+shortCells₂ m d (width D)
  ⟨(shortBudget child D).steps, top, shortWords m d (width D)+addressBits top+2⟩

theorem shortBudget₂_covers {m d} (child : ℕ) (D : Mat m d) : CoveredBy (shortBudget child D) (shortBudget₂ child D) := by
  have top := Nat.add_le_add_left (le_max_left (shortCells m d (width D)) ((m+d+2)^96*(width D+2))) child
  exact ⟨top, Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size top) _) 2⟩

/-- The larger short window fits from the actual post-allocation base. The
persistent cursor is still bounded using the descriptors and planes of this visit. -/
theorem reserve_short_budget₂ {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) :
    CoveredBy (shortBudget₂ (visitWork p B j+7) (visitDual B j)) (reserveStar.budget p B) := by
  let x := m+d+2
  let W := width B
  let D := visitDual B j
  let child := visitWork p B j+7
  let s := reserveSlice m d W
  have hx : 2≤x := by dsimp only [x]; omega
  have xj : m+(d-j)+2 ≤ x := by dsimp only [x]; omega
  have old : child+shortCells m (d-j) (width D) ≤ reserveTop p B := (reserve_short_budget p B ad hp hj).1
  have front : visitNode p B j+_ ≤ p+(6*j+1)*s := reserve_frontier p B ad hp j hj.le
  have moved : visitWork p B j ≤ visitNode p B j+s := reserve_planes (visitNode p B j) m d (d-j) W (Nat.sub_le ..)
  have seven : 7 ≤ s := reserve_slice_seven m d W
  have cur : child ≤ p+(6*j+3)*s := by
    dsimp only [child]; simp only [Nat.add_mul,Nat.one_mul] at *; omega
  have dbl := (Nat.mul_le_mul_right s (by omega : 2*(6*j+3) ≤ 16*(d+2))).trans (reserve_slice_total m d W)
  rw [Nat.mul_assoc] at dbl
  have magnitude := Nat.mul_le_mul (Nat.pow_le_pow_left xj 96) (reserve_dual_width B ad j)
  rw [←Nat.mul_assoc,←pow_add] at magnitude
  change (m+(d-j)+2)^96*(width D+2) ≤ x^112*(W+2) at magnitude
  have grow : x^1 ≤ x^16 := Nat.pow_le_pow_right (by omega) (by decide)
  have two : 2≤x^16 := hx.trans (by simpa using grow)
  have pad : 2*(x^112*(W+2)) ≤ reserveCells m d W := by
    calc
      _ ≤ x^16*(x^112*(W+2)) := Nat.mul_le_mul_right _ two
      _ = x^128*(W+2) := by rw [←Nat.mul_assoc,←pow_add]
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  have extra : child+(m+(d-j)+2)^96*(width D+2) ≤ reserveTop p B := by
    change _ ≤ p+reserveCells m d W
    omega
  have top : (shortBudget₂ child D).top ≤ reserveTop p B := by
    change child+max _ _ ≤ _
    rcases le_total (shortCells m (d-j) (width D)) ((m+(d-j)+2)^96*(width D+2)) with h|h
    · simpa only [max_eq_right h] using extra
    · simpa only [max_eq_left h] using old
  exact ⟨top,Nat.add_le_add_right (Nat.add_le_add (reserve_short_words B ad j) (Nat.size_le_size top)) 2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
