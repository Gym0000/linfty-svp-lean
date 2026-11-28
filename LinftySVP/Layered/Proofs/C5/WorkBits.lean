import LinftySVP.Layered.Proofs.C5.WorkBitsKernel
import LinftySVP.Layered.Proofs.C5.WorkBitsRounds
import LinftySVP.Layered.Proofs.C5.WorkBitsWindow

/-! Explicit bit bounds for the C5 run and the counters retained by its
query wrappers. All work here is the work of the selected execution. -/
namespace LinftySVP.Layered.Main.C5
open Algorithm Model FasterSVP.GDD26 WorkBits

theorem runReduction_work_bound {n} (A : RationalBasis n) (h : ValidInput A) :
    (runReduction A).work ≤ 3^n * (max (2^160) (width A))^(10^80) := by
  let x := max (2^160) (width A)
  have hx : Large x := Nat.le_max_left ..
  have pr := outer_at hx A h (Nat.le_max_right ..)
  have ranks : 4^max 63 (blockLength n) ≤ 3^n*x^1 := by
    apply (outer_exp n).trans
    rw [Nat.mul_comm (4^65),pow_one]
    exact Nat.mul_le_mul_left _ ((by decide : 4^65 ≤ 2^160).trans hx)
  have total := profile_sum hx pr (by decide : 1 ≤ 4) (Nat.one_le_pow n 3 (by decide)) ranks
    (t := 10^44) (fun B pos full w => exact_at (hx.pow (by decide)) B pos full w)
  exact total.trans (Nat.mul_le_mul_left _ (power_raise hx le_rfl (by decide)))

theorem gamma_work_bits {a : Input} {ell : ℚ} (he : ell ∈ scaleGrid a.B a.valid.1)
    {g : Gamma a.n} (hg : GammaAt a ell g) (h : ValidInput g.basis) :
    bits ((runReduction g.basis).work : ℤ) ≤ stdWidth a :=
  gamma_word he hg (runReduction_work_bound g.basis h)

theorem reachable_work_bits {a : Input} {A : RationalBasis a.n} (h : Impl.ReduceBasis.Top.ReachableRequest a A) :
    bits ((runReduction A).work : ℤ) ≤ stdWidth a := by
  obtain ⟨⟨valid,ell,he,g,hg,rfl⟩,_⟩ := h
  exact gamma_work_bits he hg valid

/-- Register 218 returns the work of this particular provider call. -/
theorem exact_call_work_le {n} (A : RationalBasis n) (h : ValidInput A) {q : Query}
    (occurs : q ∈ (runReduction A).calls) : (exactMV q.basis).work ≤ (runReduction A).work := by
  have pr := outer_at (x := max (2^160) (width A)) (Nat.le_max_left ..) A h (Nat.le_max_right ..)
  obtain ⟨_,_,_,_,counter,_⟩ := pr.children q occurs
  rw [←counter]
  exact Run.recorded_work_le _ occurs

theorem exact_call_work_bits {a : Input} {A : RationalBasis a.n} (h : Impl.ReduceBasis.Top.ReachableRequest a A)
    {q : Query} (occurs : q ∈ (runReduction A).calls) : bits ((exactMV q.basis).work : ℤ) ≤ stdWidth a :=
  (Nat.size_le_size (exact_call_work_le A h.1.1 occurs)).trans (reachable_work_bits h)

end LinftySVP.Layered.Main.C5
