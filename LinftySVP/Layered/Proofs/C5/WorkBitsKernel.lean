import LinftySVP.Layered.Proofs.C5.WorkBitsCondition
import LinftySVP.Layered.Proofs.C5.WorkBitsVoronoi
import LinftySVP.Layered.Proofs.C5.WorkBitsQueries

namespace LinftySVP.Layered.Main.C5.WorkBits
open Algorithm Model FasterSVP.GDD26 Preprocessing

/-- The half-rank oracle is paid once per recorded query, at that query's
own basis. The height factor for the prepared solver is independent of the
number of conditioning prefixes. -/
theorem exact_at {x m d} (hx : Large x) (B : Mat m d) (hd : 0 < d)
    (h : FullColRank B) (ws : width B ≤ x) :
    (exactMV B).work ≤ 4^d*x^(10^44) := by
  obtain ⟨pr,sizes⟩ := conditioner_at hx B h ws
  have slope : 8^max 3 (half d) ≤ 4^d*x^1 := by
    apply (half_exp d).trans
    rw [Nat.mul_comm 512,pow_one]
    exact Nat.mul_le_mul_left _ ((by decide : 512 ≤ 2^160).trans hx)
  have pre := profile_sum hx pr (by decide : 1 ≤ 8) (Nat.one_le_pow d 4 (by decide)) slope
    (t := 100000000) (fun C _ full w => basic_at (hx.pow (by decide)) C full w)
  have setup : (conditioner B).work ≤ 4^d*x^(10^43) :=
    pre.trans (Nat.mul_le_mul_left _ (power_raise hx le_rfl (by decide)))
  have dd : d ≤ x := by unfold width at ws; omega
  have height : 4^d*(32*(d+1)^5+1) ≤ 4^d*x^16 := Nat.mul_le_mul_left _ (by cwork_bound hx)
  apply (mapped_at hx B (conditioner B) h ws (conditioner_unit B h) (conditioned_cap B hd h)
    (by decide) (by decide) setup height sizes).trans
  exact Nat.mul_le_mul_left _ (power_raise hx le_rfl (by decide))

end LinftySVP.Layered.Main.C5.WorkBits
