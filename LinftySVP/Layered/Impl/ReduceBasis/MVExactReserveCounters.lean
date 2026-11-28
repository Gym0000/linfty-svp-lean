import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserve
import LinftySVP.Layered.Proofs.C5.WorkBitsKernel
import LinftySVP.Layered.Impl.ReduceBasis.TopFillPeak

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps Preprocessing

/-- The bit length of the counter, including its rank-dependent factor.
Taking the binary length keeps the original encoding width to degree one. -/
theorem reserve_work_bits {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {n : ℕ}
    (h : n ≤ (exactMV B).work) : n.size ≤ reserveWords m d (width B) := by
  let W := width B
  let X := max (2^160) W
  have cost := C5.WorkBits.exact_at (x := X) (le_max_left ..) B ad.positive ad.independent (le_max_right ..)
  have bitsX : X.size ≤ 161+W := by
    rcases le_total W (2^160) with small|large
    · rw [show X=2^160 from max_eq_left small]
      exact (by decide : ((2:ℕ)^160).size ≤ 161).trans (Nat.le_add_right ..)
    · rw [show X=W from max_eq_right large]
      exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (Nat.le_add_left ..)
  have a := natSize_pow_le 4 d
  have b := natSize_pow_le X (10^44)
  have u := Encoding.natSize_mul_le (4^d) (X^(10^44))
  have small := Nat.size_le_size (h.trans cost)
  have dx : d ≤ W := by unfold W C5.width; omega
  have mul := Nat.mul_le_mul_left (10^44) bitsX
  have digit : (4:ℕ).size = 3 := by decide
  rw [digit] at a
  have localBound : n.size ≤ 2^304*(W+2) := by
    rw [Nat.mul_add] at mul ⊢
    omega
  exact localBound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 ≤ m+d+2) 304))

theorem reserve_prefix_work {m d} (B : Mat m d) (j : ℕ) (hj : j≤d) :
    (conditionPrefix B j).work ≤ (exactMV B).work := by
  have past : (conditionPrefix B j).work ≤ (conditioner B).work := by
    change _ ≤ (conditionPrefix B d).work
    rw [prefix_work_sum B j hj,prefix_work_sum B d le_rfl]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hj) (fun _ _ _ => Nat.zero_le _)) _
  have pool := Mapped.pooled (@exactMV) B (conditioner B) rfl
  have charged := (SlideOracle.query_fields (@exactMV) B).2.2.1
  omega

theorem reserve_prefix_counters {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (j : ℕ)
    (hj : j≤d) :
    let s := conditionPrefix B j
    s.work.size ≤ reserveWords m d (width B) ∧ s.localOps.size ≤ reserveWords m d (width B) ∧
      s.peak.size ≤ reserveWords m d (width B) := by
  intro s
  have work : s.work ≤ (exactMV B).work := reserve_prefix_work B j hj
  have peak : Top.FillPeak.Good s :=
    Top.FillPeak.bindGood _ _ (Top.FillPeak.lllGood _) (Top.FillPeak.foldGood _ _
      (fun _ _ => Top.FillPeak.conditionGood _ _ _) _)
  exact ⟨reserve_work_bits B ad work, reserve_work_bits B ad ((Nat.le_add_right ..).trans work),
    reserve_work_bits B ad (peak.trans work)⟩

theorem reserve_record_counter {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j≤d)
    (q : Query) (hit : q ∈ (conditionPrefix B j).calls) : q.ops.size ≤ reserveWords m d (width B) := by
  have le := List.single_le_sum (fun (x : ℕ) _ => Nat.zero_le x) q.ops (List.mem_map_of_mem (f := Query.ops) hit)
  exact reserve_work_bits B ad ((le.trans (Nat.le_add_left ..)).trans (reserve_prefix_work B j hj))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
