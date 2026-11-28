import LinftySVP.Layered.Impl.Gamma

/-! The joint value and operation-count model at the physical branch. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma.ModelLaw
open Algorithm Structured Model
open scoped Classical

def charge {n : ℕ} (B : RationalBasis n) (p : ℕ) (z : ℤ) : ℕ :=
  if 0 < z ∧ z.toNat-1 < p^n-1 then overhead n (inputSize B) else 0

def packet {n : ℕ} (B : RationalBasis n) (p : ℕ) (z : ℤ) :=
  answerWords gammaWords (finish B p z)

def continuation {n : ℕ} (B : RationalBasis n) (p : ℕ) (z : ℤ) :=
  costed (charge B p z) (packet B p z)

theorem joint {n : ℕ} (B : RationalBasis n) (p : ℕ) :
    mapC (answerWords gammaWords) (Model.gamma B p) =
      (Pilot.CoordinateDraw.model (p^n-1,attempts n (inputSize B))).bind (continuation B p) := by
  unfold Model.gamma andThen uniform mapC
  simp only [Comp.bind_assoc,Comp.pure_bind]
  congr 1
  funext z
  by_cases good : 0 < z ∧ z.toNat-1 < p^n-1
  · have rank : z.toNat-1+1 = z.toNat := by omega
    simp [good, continuation, charge, packet, finish, rank, costed]
    rfl
  · simp [good, continuation, charge, packet, finish, costed, Comp.pay,
      show Comp.tick 0 = Comp.pure () from rfl]

theorem support_range {n : ℕ} {B : RationalBasis n} {p : ℕ} {z : ℤ}
    (hm : 0 < p^n-1)
    (hz : z ∈ (Pilot.CoordinateDraw.model (p^n-1,attempts n (inputSize B))).value.support) :
    0 ≤ z ∧ (0 < z → z.toNat-1 < p^n-1) := by
  have range := tag_range hm hz
  exact ⟨range.1,fun _ => by omega⟩

theorem charge_of_support {n : ℕ} {B : RationalBasis n} {p : ℕ} {z : ℤ}
    (hm : 0 < p^n-1)
    (hz : z ∈ (Pilot.CoordinateDraw.model (p^n-1,attempts n (inputSize B))).value.support) :
    charge B p z = if 0 < z then overhead n (inputSize B) else 0 := by
  by_cases h : 0 < z
  · simp [charge,h,(support_range hm hz).2 h]
  · simp [charge,h]

private theorem pay_dist {α : Type} (k : ℕ) (c : Comp α) :
    (Comp.pay k c).dist = c.dist.map (fun z => (z.1,k+z.2)) := by
  simp [Comp.pay,Comp.tick,Comp.bind]

private theorem counted_fee {m k : ℕ} {x : Pilot.CoordinateDraw.Cursor}
    {z : Pilot.CoordinateDraw.Cursor × ℕ}
    (hz : z ∈ (x.counted m k 25).dist.support) : 25 ≤ z.2 := by
  unfold Pilot.CoordinateDraw.Cursor.counted at hz
  obtain ⟨b,_,h⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  rw [Comp.dist_pay_pure] at hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
  exact Nat.le_add_left .. 

/-- Every return has executed at least the first counted trial iteration. -/
theorem draw_fee {m r : ℕ} (hr : 0 < r) {z : ℤ × ℕ}
    (hz : z ∈ (Pilot.CoordinateDraw.model (m,r)).dist.support) : 25 ≤ z.2 := by
  open Pilot.CoordinateDraw in
  have active : (Cursor.start (Nat.clog 2 m) r).active (Nat.clog 2 m) r = true := by
    simp [Cursor.active,Cursor.start,hr]
  unfold Pilot.CoordinateDraw.model at hz
  simp only [Comp.pay_pure_bind] at hz
  obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  rw [pay_dist] at hx
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  have pos : 0 < Pilot.CoordinateDraw.rounds m r := Nat.mul_pos hr (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [hj,Comp.loop,ite_eq_left active,pay_dist] at hv
  obtain ⟨u,hu,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hv
  obtain ⟨first,firstMem,restMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hu
  obtain ⟨tail,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp restMem
  have passed := counted_fee firstMem
  change 25 ≤ 6+(3+(first.2+tail.2))+y.2
  omega

theorem draw_fee_of_bound {m r K : ℕ} (hr : 0 < r) {z : ℤ}
    (hz : z ∈ (Pilot.CoordinateDraw.model (m,r)).value.support)
    (bill : ∀ k, (z,k) ∈ (Pilot.CoordinateDraw.model (m,r)).dist.support → k ≤ K) : 25 ≤ K := by
  obtain ⟨⟨v,k⟩,hv,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  change v = z at eq
  subst v
  exact (draw_fee hr hv).trans (bill k hv)

theorem support_transport {x y : ℕ × ℕ} (same : x = y) {z : ℤ}
    (h : z ∈ (Pilot.CoordinateDraw.model x).value.support) :
    z ∈ (Pilot.CoordinateDraw.model y).value.support := by cases same; exact h

end LinftySVP.Layered.Main.Impl.Gamma.ModelLaw
