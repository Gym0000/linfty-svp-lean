import LinftySVP.Algorithm.Scales

/-!
The stopping index of the physical multiplicative scale iterator. All executable
values are rational endpoints and the dimension; shortest length is used only
through the existing coverage theorem.
-/

noncomputable section
set_option Elab.async false

namespace LinftySVP.Implementation.ClosureScaleGridMath

open Algorithm
open FasterSVP.GDD26 (encRat size)

variable {n : ℕ}

theorem ratio_gt_one (hn : 1 ≤ n) : 1 < 1 + rationalEta n := by
  have he : 0 < rationalEta n := by unfold rationalEta; positivity
  linarith

theorem ratio_eq (hn : 1 ≤ n) :
    1 + rationalEta n = ((n ^ 3 + 1 : ℕ) : ℚ) / ((n ^ 3 : ℕ) : ℚ) := by
  push_cast
  unfold rationalEta
  field_simp

theorem scaleAt_lt_succ (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) (j : ℕ) : scaleAt B j < scaleAt B (j + 1) := by
  rw [scaleAt_succ]
  have hp := scaleAt_pos B hn hB j
  have hr := ratio_gt_one hn
  nlinarith

theorem scaleAt_strictMono (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : StrictMono (scaleAt B) :=
  strictMono_nat_of_lt_succ (scaleAt_lt_succ B hn hB)

theorem exists_above (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    ∃ j, (scaleUpper B hn : ℚ) < scaleAt B j :=
  ⟨scaleSteps B + 1, (scaleSteps_reaches B hn hB).trans_lt
    (scaleAt_lt_succ B hn hB (scaleSteps B))⟩

/-- First rejected index. It is a proof-level stopping/count specification,
not a value supplied to the runtime iterator. -/
def firstAbove (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) : ℕ :=
  Nat.find (exists_above B hn hB)

theorem firstAbove_above (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    (scaleUpper B hn : ℚ) < scaleAt B (firstAbove B hn hB) :=
  Nat.find_spec (exists_above B hn hB)

theorem lt_firstAbove_iff (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    (j : ℕ) : j < firstAbove B hn hB ↔ scaleAt B j ≤ (scaleUpper B hn : ℚ) := by
  constructor
  · intro hj
    exact le_of_not_gt (Nat.find_min (exists_above B hn hB) hj)
  · intro hj
    by_contra h
    exact (not_lt_of_ge hj) ((firstAbove_above B hn hB).trans_le
      ((scaleAt_strictMono B hn hB).monotone (by omega)))

theorem firstAbove_le_iff (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0)
    (j : ℕ) : firstAbove B hn hB ≤ j ↔ (scaleUpper B hn : ℚ) < scaleAt B j := by
  simpa only [not_lt, not_le] using not_congr (lt_firstAbove_iff B hn hB j)

theorem firstAbove_le (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    firstAbove B hn hB ≤ scaleSteps B + 1 :=
  Nat.find_min' (exists_above B hn hB) ((scaleSteps_reaches B hn hB).trans_lt
    (scaleAt_lt_succ B hn hB (scaleSteps B)))

theorem scaleIndices_eq_range (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) : scaleIndices B hn = List.range (firstAbove B hn hB) := by
  let K := firstAbove B hn hB
  have hK : K ≤ scaleSteps B + 1 := firstAbove_le B hn hB
  have he : scaleSteps B + 1 = K + (scaleSteps B + 1 - K) := by omega
  unfold scaleIndices
  rw [he, List.range_add, List.filter_append]
  have ha : (List.range K).filter
      (fun j => decide (scaleAt B j ≤ (scaleUpper B hn : ℚ))) = List.range K := by
    apply List.filter_eq_self.mpr
    intro j hj
    simpa only [decide_eq_true_eq] using
      (lt_firstAbove_iff B hn hB j).mp (List.mem_range.mp hj)
  have hb : ((List.range (scaleSteps B + 1 - K)).map (K + ·)).filter
      (fun j => decide (scaleAt B j ≤ (scaleUpper B hn : ℚ))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    intro hj
    have := (lt_firstAbove_iff B hn hB (K + i)).mpr (of_decide_eq_true hj)
    change K + i < K at this
    omega
  rw [ha, hb, List.append_nil]

theorem scaleGrid_eq_range (B : RationalBasis n) (hn : 1 ≤ n)
    (hB : B.det ≠ 0) :
    scaleGrid B hn = (List.range (firstAbove B hn hB)).map (scaleAt B) := by
  rw [scaleGrid, scaleIndices_eq_range B hn hB]

theorem scaleGrid_length (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    (scaleGrid B hn).length = firstAbove B hn hB := by
  rw [scaleGrid_eq_range B hn hB, List.length_map, List.length_range]

theorem firstAbove_polynomial (B : RationalBasis n) (hn : 1 ≤ n) (hB : B.det ≠ 0) :
    firstAbove B hn hB ≤ 54 * (n + size B + 1) ^ 7 + 1 := by
  exact (firstAbove_le B hn hB).trans (Nat.add_le_add_right (scaleSteps_polynomial B hn) 1)

/-- This includes the first rejected scale, which is compared with the upper
endpoint before the runtime iterator stops. -/
theorem scaleAt_encoding_with_stop (B : RationalBasis n) (hn : 1 ≤ n)
    (j : ℕ) (hj : j ≤ scaleSteps B + 1) :
    (encRat (scaleAt B j)).length ≤
      2 * n + 312 * size B ^ 4 + 14 +
        (54 * (n + size B + 1) ^ 7 + 1) * (4 * n ^ 3 + 12) := by
  have hl := scaleAt_encoding_le B hn j
  have hi := Nat.mul_le_mul_left 6 (inverse_size_polynomial B hn)
  have hsteps := Nat.add_le_add_right (scaleSteps_polynomial B hn) 1
  have hm := Nat.mul_le_mul_right (4 * n ^ 3 + 12) (hj.trans hsteps)
  omega

end LinftySVP.Implementation.ClosureScaleGridMath
