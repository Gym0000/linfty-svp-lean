import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBounds
import LinftySVP.Layered.Proofs.C5.WorkBitsQueries
import LinftySVP.Layered.Proofs.C5.WorkBitsSlide
import LinftySVP.Layered.Proofs.C5.WorkBitsVoronoi

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 WorkBits

/-- Actual fees include the sum of basicMV work over the recorded occurrences.
Taking binary length leaves only one power of the incoming encoding width. -/
theorem short_work_bits {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D) :
    (shortVia (@basicMV) D (half d)).work.size ≤ shortWords m d (width D) := by
  let W := width D
  let x := max (2^160) W
  let k := half d
  let K := 10^27+0+10^27*100000000+2
  have hx : Large x := le_max_left .. 
  obtain ⟨lo,hi,kd⟩ := SlideOracleV2.half_range large
  have pr := short_at hx (@basicMV) D k ad.independent (le_max_right ..) lo hi (basic_exact _)
  have total : (shortVia (@basicMV) D k).work ≤ 8^k*x^K := profile_sum (b := 8) (E := 8^k) (j := 0) (t := 100000000) hx pr
    (by decide) (Nat.one_le_pow k 8 (by decide)) (by simp)
    (fun B _ rank within => basic_at (hx.pow (by decide)) B rank within)
  have xp : x ≤ 2^(160+W) := max_le (Nat.pow_le_pow_right (by decide) (by omega))
    ((Nat.lt_two_pow_self (n := W)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have paid : (shortVia (@basicMV) D k).work ≤ 2^(3*k+(160+W)*K) := by
    apply total.trans
    rw [pow_add 2 (3*k) _,pow_mul 2 3 k,pow_mul 2 (160+W) K]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xp _)
  have bits := Nat.size_le.mpr (paid.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
  have dim : k ≤ W := kd.trans (by dsimp only [W,C5.width]; omega)
  have scale : 160*K+4 ≤ (m+d+2)^256 :=
    (show 160*K+4 ≤ 2^256 by decide).trans (Nat.pow_le_pow_left (show 2 ≤ m+d+2 by omega) _)
  apply bits.trans
  apply (Nat.le_trans _ (Nat.mul_le_mul_right (W+2) scale))
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
