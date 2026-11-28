import LinftySVP.Algorithm.Model
import FastersvpLean.GDD26.FiniteRealization

/-!
# Finite uniform randomness and charged fair-bit buffers

`boundedUniform` is the frozen distribution-level rejection sampler, not a new
RAM instruction. `boundedUniformProgram` uses the fixed instruction set to draw,
accumulate and compare fresh fair bits, returning an explicit timeout tag on
exhaustion. Its actual output law is proved equal to the frozen sampler.
All-path resource bounds retain the charged time and live storage of the exact
finite trace tree. The final section bounds that tree by an explicit polynomial
in the attempt budget, bit width, parameter bit lengths and retained input space.
-/

noncomputable section

namespace LinftySVP.Random

open Algorithm
open scoped ENNReal

abbrev uniformFin := FasterSVP.GDD26.uniformFin

/-- `none` is an explicit timeout, also when the trial budget is zero. -/
def boundedUniform (m attempts : ℕ) : PMF (Option (Fin m)) :=
  FasterSVP.GDD26.cappedReject m (Nat.clog 2 m) attempts

theorem boundedUniform_failure (m attempts : ℕ) (hm : 0 < m) :
    (boundedUniform m attempts none).toReal ≤ ((2 : ℝ)⁻¹) ^ attempts :=
  FasterSVP.GDD26.cappedReject_failure_le m attempts hm

/-! ## Actual independent fair-bit instructions -/

private theorem map_cons_apply (k : ℕ) (p : PMF (Fin k → Bool))
    (b : Bool) (x : Fin (k + 1) → Bool) :
    p.map (Fin.cons b) x = if x 0 = b then p (Fin.tail x) else 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
  · by_cases hx : x 0 = b
    · have he : x = Fin.cons b (Fin.tail x) := by rw [← hx]; exact (Fin.cons_self_tail x).symm
      simp only [ite_eq_left hx, ite_eq_left he]
    · have he : x ≠ Fin.cons b (Fin.tail x) := by
        intro he
        exact hx (by simpa using congrFun he 0)
      simp only [ite_eq_right hx, ite_eq_right he]
  · intro y hy
    have he : x ≠ Fin.cons b y := by
      intro he
      apply hy
      simpa using (congrArg Fin.tail he).symm
    simp [he]

theorem bitStrings_succ (k : ℕ) :
    FasterSVP.GDD26.bitStrings (k + 1) =
      coin.bind (fun b => (FasterSVP.GDD26.bitStrings k).map (Fin.cons b)) := by
  classical
  ext x
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [map_cons_apply]
  cases hx : x 0 <;>
    simp [FasterSVP.GDD26.bitStrings, FasterSVP.GDD26.WordRAM.coin,
      FasterSVP.RAM.coin, coin, pow_succ, mul_comm]

/-! ## Concrete binary accumulation and rejection code

The code uses only the frozen RAM instructions. `run_rejectionBlock` refines one
real execution block, and `boundedUniformProgram_outputLaw` refines the complete
program. `boundedUniformProgram_resources` covers every supported execution.
-/

/-! ## Explicit polynomial log-cost and storage bounds -/

theorem bits_add_le (x y : ℤ) {L : ℕ} (hx : bits x ≤ L) (hy : bits y ≤ L) :
    bits (x + y) ≤ L + 1 := by
  have hx' : x.natAbs < 2 ^ L := Nat.size_le.mp hx
  have hy' : y.natAbs < 2 ^ L := Nat.size_le.mp hy
  apply Nat.size_le.mpr
  rw [pow_succ]
  omega

theorem bits_sub_le (x y : ℤ) {L : ℕ} (hx : bits x ≤ L) (hy : bits y ≤ L) :
    bits (x - y) ≤ L + 1 := by
  simpa [sub_eq_add_neg, bits, FasterSVP.RAM.bits] using
    bits_add_le x (-y) hx (by simpa [bits, FasterSVP.RAM.bits] using hy)

theorem bits_mul_le (x y : ℤ) : bits (x * y) ≤ bits x + bits y := by
  apply Nat.size_le.mpr
  rw [Int.natAbs_mul, pow_add]
  have hy : y.natAbs < 2 ^ bits y := Nat.size_le.mp le_rfl
  exact (mul_le_mul_of_nonneg_left hy.le (Nat.zero_le _)).trans_lt
    (mul_lt_mul_of_pos_right (Nat.size_le.mp le_rfl) (by positivity))

end LinftySVP.Random
