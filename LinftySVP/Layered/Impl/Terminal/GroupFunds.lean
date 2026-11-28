import LinftySVP.Layered.Impl.Terminal.GroupChargeRaw
import LinftySVP.Layered.Impl.Terminal.Reservation

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Model Directory

theorem groups_units (n len ls : ℕ) (pos : 0<len) : GroupCount.charge n len ls ≤ 1+2^n+len := by
  unfold GroupCount.charge
  split
  · rename_i light
    have sq := (Machine.light_iff n len pos).mp light
    by_cases zero : ls=0
    · simp [zero]; omega
    by_cases all : len≤ls
    · simp [Nat.sub_eq_zero_of_le all]; omega
    have prod := Nat.mul_le_mul (by omega : ls≤len-1) (by omega : len-ls≤len-1)
    omega
  · exact le_rfl

/-- The starting debit leaves enough money for the very first group, for
all nonempty lists within the original two list caps. -/
theorem first_group_fits (n S l r len ls : ℕ) (lc : l≤Lcap n) (rc : r≤Lcap n) (live : 0<len) (size : len≤l+r) :
    (1+l+r)*overhead n S + GroupCount.charge n len ls*overhead n S ≤ Wcap n S := by
  let H := 2^h n
  have H2 : 2≤H := by
    have := parameter_le_two_pow_h n
    have p := Nat.le_mul_of_pos_left ((n+2)^10) (Q_pos n)
    have q := Nat.le_self_pow (by decide : (10:ℕ)≠0) (n+2)
    dsimp [H]; omega
  have cap : Lcap n ≤ 3^n * H^5 := by
    calc
      Lcap n = k n*H^5 := by
        change Implementation.ClosureThreshold.Lmax n=_
        rw [Implementation.ClosureThreshold.Lmax_eq]; dsimp [H]
        rw [Nat.mul_comm 3 (h n),Nat.mul_comm 2 (h n),pow_mul,pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (k_le_three_pow n)
  have first := groups_units n len ls live
  have tw := Nat.pow_le_pow_left (by decide : 2≤3) n
  have p3 : 1≤3^n := Nat.one_le_pow _ _ (by decide)
  have q3 : 3^n≤3^n*H^5 := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have extra := Nat.mul_le_mul_left (3^n*H^5) ((by decide : 8≤2^3).trans (Nat.pow_le_pow_left H2 3))
  rw [← Nat.add_mul]
  change _ ≤ 3^n*2^(8*h n)*overhead n S
  rw [Nat.mul_comm 8 (h n),pow_mul]
  apply Nat.mul_le_mul_right
  change _ ≤ 3^n*H^8
  rw [show 8=5+3 by decide,pow_add,← Nat.mul_assoc]
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Termination
