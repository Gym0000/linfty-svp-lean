import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCVPModel
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOrigin

/-! Intrinsic operand widths of VEnum. Matrix dimensions stay outside the
data width, including in the bounds for unreduced score cross-products. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV

def arithmeticWords₂ (m d W : ℕ) := 64 * (m+d+2)^2 * (W+2)

theorem small_le_arithmeticWords₂ (m d E : ℕ) : 16*(E+4) ≤ arithmeticWords₂ m d E := by
  unfold arithmeticWords₂
  ring_nf
  omega

theorem arithmeticWords₂_mono {m d W E : ℕ} (h : W ≤ E) :
    arithmeticWords₂ m d W ≤ arithmeticWords₂ m d E :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right h 2)

theorem enumArithmetic_bounds {m d W E : ℕ} (hW : W ≤ E) :
    2 * ratioValW m d W + 1 ≤ arithmeticWords₂ m d E ∧
    2 * rowOperandLimit d W + 1 ≤ arithmeticWords₂ m d E ∧
    2 * (2 * ratioSumW m d W + 1) + 1 ≤ arithmeticWords₂ m d E ∧
    2 * residualWidth d W + 1 ≤ arithmeticWords₂ m d E ∧
    max 2 (max W (max d.size (1+d*(W+1)).size)) ≤ arithmeticWords₂ m d E := by
  have mono := arithmeticWords₂_mono (m := m) (d := d) hW
  have h₁ := size_le_self d
  have h₂ := size_le_self (1+d*(W+1))
  suffices H : 2 * ratioValW m d W + 1 ≤ arithmeticWords₂ m d W ∧
      2 * rowOperandLimit d W + 1 ≤ arithmeticWords₂ m d W ∧
      2 * (2 * ratioSumW m d W + 1) + 1 ≤ arithmeticWords₂ m d W ∧
      2 * residualWidth d W + 1 ≤ arithmeticWords₂ m d W ∧
      max 2 (max W (max d.size (1+d*(W+1)).size)) ≤ arithmeticWords₂ m d W by
    omega
  simp only [ratioValW, ratioSumW, ratioTermW, rowOperandLimit, residualWidth, rowWidth,
    arithmeticWords₂, max_le_iff]
  ring_nf at *
  omega

theorem enumOrigin_bound {m d W E : ℕ} (hW : W ≤ 2*E) :
    UniformPrepared.originWords m d W ≤ arithmeticWords₂ m d E := by
  have row : rowWidth d W ≤ rowWidth d (2*E) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
  have res : residualWidth d W ≤ residualWidth d (2*E) := by
    dsimp only [residualWidth]; omega
  have sc : scoreWidth m d W ≤ scoreWidth m d (2*E) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
  suffices H : UniformPrepared.originWords m d (2*E) ≤ arithmeticWords₂ m d E by
    simp only [UniformPrepared.originWords, rowOperandLimit, scoreOperandLimit, max_le_iff] at H ⊢
    omega
  simp only [UniformPrepared.originWords, scoreOperandLimit, scoreWidth, residualWidth,
    rowOperandLimit, rowWidth, arithmeticWords₂, max_le_iff]
  ring_nf
  omega

def enumWords₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :=
  arithmeticWords₂ m d (enumBase B t V) + (ops+(C5.enumerate B V t).localOps).size +
    (max pk (C5.enumerate B V t).peak).size

theorem ledger_le_enumWords₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    (ops+(C5.enumerate B V t).localOps).size ≤ enumWords₂ B t V ops pk := by
  unfold enumWords₂; omega

theorem peakLedger_le_enumWords₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    (max pk (C5.enumerate B V t).peak).size ≤ enumWords₂ B t V ops pk := by
  unfold enumWords₂; omega

theorem base_le_enumWords₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (ops pk : ℕ) :
    4*enumBase B t V+8 ≤ enumWords₂ B t V ops pk := by
  have := small_le_arithmeticWords₂ m d (enumBase B t V)
  unfold enumWords₂; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
