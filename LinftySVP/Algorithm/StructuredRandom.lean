import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Random.BoundedUniform

/-!
# A fixed source sampler with runtime parameters

Cells 0, 1, 2 contain the modulus, bit width, and attempt budget.  The source
text is independent of all three values.  Cells 3 through 14 form its declared
workspace; cell 4 is the returned tag (zero for timeout, `x+1` for success),
and cell 13 records which subsequent caller branch ran (1 or 2).

The width ABI accepts `Nat.clog 2 m`, including width zero for the singleton.
Every fresh bit is an actual `Op.fairBit` encounter in a runtime `while`.
-/

noncomputable section

namespace LinftySVP.Algorithm.Structured.RuntimeRandom

/-- Proof observation of a binary digit; this is not a source operation. -/
def digitValue (b : Bool) : ℕ := if b then 1 else 0

/-- The mathematical integer law of the runtime accumulator. -/
def drawValue : ℕ → ℕ → ℕ → PMF ℕ
  | 0, x, _ => PMF.pure x
  | k + 1, x, w => coin.bind fun b => drawValue k (x + digitValue b * w) (2 * w)

theorem drawValue_bitStrings (k x w : ℕ) :
    drawValue k x w = (FasterSVP.GDD26.bitStrings k).map
      (fun b => x + w * (FasterSVP.GDD26.bitValueEquiv k b).val) := by
  induction k generalizing x w with
  | zero =>
      simp only [drawValue]
      have he : (fun b : Fin 0 → Bool =>
          x + w * (FasterSVP.GDD26.bitValueEquiv 0 b).val) = fun _ => x := by
        funext b
        have hv := (FasterSVP.GDD26.bitValueEquiv 0 b).isLt
        simp only [pow_zero] at hv
        simp
      rw [he]
      simpa only [Function.const_def] using
        (PMF.map_const (FasterSVP.GDD26.bitStrings 0) x).symm
  | succ k ih =>
      rw [drawValue, LinftySVP.Random.bitStrings_succ, PMF.map_bind]
      congr 1
      funext b
      rw [ih, PMF.map_comp]
      congr 1
      funext bs
      simp only [Function.comp_def]
      rw [FasterSVP.GDD26.bitValueEquiv_val,
        FasterSVP.GDD26.bitValueEquiv_val, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
        Fin.cons_succ, Fin.val_succ, pow_succ]
      simp only [Finset.mul_sum]
      dsimp [digitValue]
      ring_nf
      simp only [Finset.mul_sum]
      congr 2
      funext i
      ring

theorem drawValue_zero (k : ℕ) :
    drawValue k 0 1 = (FasterSVP.GDD26.bitsUniform k).map Fin.val := by
  rw [drawValue_bitStrings, FasterSVP.GDD26.bitsUniform, PMF.map_comp]
  simp [Function.comp_def]

def accept (m x : ℕ) : Option (Fin m) := if h : x < m then some ⟨x, h⟩ else none

theorem drawValue_trial (m k : ℕ) :
    (drawValue k 0 1).map (accept m) = FasterSVP.GDD26.rejectionTrial m k := by
  rw [drawValue_zero, PMF.map_comp]
  rfl

end LinftySVP.Algorithm.Structured.RuntimeRandom
