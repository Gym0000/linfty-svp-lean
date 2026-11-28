import LinftySVP.Layered.Impl.Merge.Table

/-! Bounds needed by the two guard sites, including the first work
reservation and a full output list. All fees refer to the original input. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge
open Algorithm Model Kit
open scoped Classical

def setupFee (n S l r : ℕ) := (3^n+l+r+1) * overhead n S

/-- Every represented pair of child lists can pay setup. The later work
guard can still stop at the first unaffordable report. -/
theorem setupFee_le {n S l r : ℕ} (hl : l ≤ Lcap n) (hr : r ≤ Lcap n) :
    setupFee n S l r ≤ Wcap n S := by
  let H := 2^(h n)
  have h4 : 4 ≤ H := (Q_ge_four n).trans <|
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < (n+2)^10)).trans (parameter_le_two_pow_h n)
  have lc : Lcap n ≤ 3^n * H^5 := by
    calc
      Lcap n = k n * H^5 := by
        change 2^(3*h n)*k n*2^(2*h n) = k n*(2^h n)^5
        rw [mul_comm 3, mul_comm 2 (h n),pow_mul,pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (k_le_three_pow n)
  have a := hl.trans lc
  have b := hr.trans lc
  have c : 3^n ≤ 3^n*H^5 := Nat.le_mul_of_pos_right _ (by positivity)
  have d : 1 ≤ 3^n := Nat.one_le_pow _ _ (by decide)
  have four : 4 ≤ H^3 := h4.trans (Nat.le_self_pow (by decide) H)
  have scaled := Nat.mul_le_mul_left (3^n*H^5) four
  have spare : 3^n*H^5 * H^3 = 3^n*2^(8*h n) := by
    dsimp [H]; rw [mul_assoc,← pow_add,← pow_mul,Nat.mul_comm (h n)]
  rw [spare] at scaled
  apply Nat.mul_le_mul_right (overhead n S)
  omega

private theorem threshold_width (a : Input) :
    Implementation.ClosureThreshold.width a.n a.S ≤ payloadBits a := by
  unfold payloadBits bootstrapBits
  omega

theorem work_width (a : Input) {left fee} (leftLe : left ≤ Wcap a.n a.S)
    (feeLe : fee ≤ Wcap a.n a.S) : (Request.workCheck (a := a) left fee).widthOK := by
  have hb := (Implementation.ClosureThreshold.Wmax_width a.n a.S).trans (threshold_width a)
  intro z hz
  change z ∈ [0, (left : ℤ), (fee : ℤ)] at hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact Nat.zero_le _
  rcases List.mem_cons.mp hz with rfl | hz
  · exact (cast_bits_le leftLe).trans hb
  obtain rfl := List.mem_singleton.mp hz
  exact (cast_bits_le feeLe).trans hb

theorem fee_le_budget (n S : ℕ) : overhead n S ≤ Wcap n S :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem guard_widths (a : Input) :
    1 + 2*(enterOps+24+leaveOps) < overhead a.n a.S := by
  have power := Nat.one_le_pow 128 (a.n+a.S+1) (by omega)
  change 1 + 2*(1+24+12) < 10^60*(a.n+a.S+1)^128
  omega

theorem guard_budget (a : Input) : 2*(enterOps+24+leaveOps) + 1 < overhead a.n a.S := by
  simpa [Nat.add_comm] using guard_widths a

/-- Space before the link, including saved registers, every cached count,
the stable bucket starts, right IDs, and all retained vector words. -/
theorem workspace_room (a : Input) {nr out : ℕ} (hr : nr ≤ Lcap a.n) (ho : out ≤ Lcap a.n) :
    31+(a.n+1)*3^a.n+3^a.n+nr+2*a.n*out+1 ≤ page a.n a.S := by
  let n := a.n
  have pad : n+34 ≤ (n+a.S+2)^2048 := by
    have sq : n+34 ≤ (n+a.S+2)^6 := by
      have lower : 2 ≤ n+a.S+2 := by omega
      have pow : 32 ≤ (n+a.S+2)^5 := Nat.pow_le_pow_left lower 5
      rw [pow_succ]
      nlinarith
    exact sq.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have room := list_table_capacity n a.S (n+34) pad
  change nr ≤ Lcap n at hr
  change out ≤ Lcap n at ho
  have cap : nr+2*n*out ≤ (4*n+16)*Lcap n :=
    calc
      _ ≤ Lcap n+(2*n)*Lcap n := Nat.add_le_add hr (Nat.mul_le_mul_left _ ho)
      _ = (2*n+1)*Lcap n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have pos := Nat.one_le_pow n 3 (by decide)
  have extra : 31+(n+1)*3^n+3^n+1 ≤ (n+34)*3^n := by
    simp only [Nat.add_mul,Nat.one_mul]; omega
  exact (show 31+(n+1)*3^n+3^n+nr+2*n*out+1 ≤ (4*n+16)*Lcap n+(n+34)*3^n by omega).trans room

end LinftySVP.Layered.Main.Impl.Merge
