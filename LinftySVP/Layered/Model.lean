import FastersvpLean.CostModel.RAM

/-!
# Counted probabilistic computations
The joint law records the returned value and its operation count. Bounded iteration
charges its taken edges and exit explicitly. Error budgets concern only the value law.
-/

noncomputable section
namespace LinftySVP.Layered

structure Comp (α : Type*) where
  dist : PMF (α × ℕ)

namespace Comp
variable {α β γ : Type*}

def pure (a : α) : Comp α := ⟨PMF.pure (a, 0)⟩
def bind (c : Comp α) (f : α → Comp β) : Comp β :=
  ⟨c.dist.bind fun x => (f x.1).dist.map fun y => (y.1, x.2 + y.2)⟩
def coin : Comp Bool := ⟨FasterSVP.RAM.coin.map fun b => (b, 1)⟩
def tick (k : ℕ) : Comp Unit := ⟨PMF.pure ((), k)⟩
def pay (k : ℕ) (c : Comp α) : Comp α := (tick k).bind fun _ => c
def value (c : Comp α) : PMF α := c.dist.map Prod.fst
def OpsLe (c : Comp α) (K : ℕ) : Prop := ∀ x ∈ c.dist.support, x.2 ≤ K

def loop (guard : α → Bool) (body : α → Comp α) (edge exitCost : ℕ) : ℕ → α → Comp α
  | 0, a => pay exitCost (pure a)
  | n+1, a => if guard a then pay edge ((body a).bind (loop guard body edge exitCost n))
              else pay exitCost (pure a)

@[simp] theorem pure_bind (a : α) (f : α → Comp β) : (pure a).bind f = f a := by
  cases h : f a with
  | mk d => simp [pure, bind, h, PMF.pure_bind]; exact PMF.map_id d
@[simp] theorem bind_pure (c : Comp α) : c.bind pure = c := by
  cases c; simp [bind, pure, PMF.pure_map]
theorem bind_assoc (c : Comp α) (f : α → Comp β) (g : β → Comp γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  simp [bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Nat.add_assoc]

@[simp] theorem value_pure (a : α) : (pure a).value = PMF.pure a := by exact PMF.pure_map _ _
theorem value_bind (c : Comp α) (f : α → Comp β) :
    (c.bind f).value = c.value.bind (fun a => (f a).value) := by
  simp [value, bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
@[simp] theorem value_pay (k : ℕ) (c : Comp α) : (pay k c).value = c.value := by
  rw [pay, value_bind]; simp [tick, value, PMF.pure_map]
theorem opsLe_bind {c : Comp α} {f : α → Comp β} {K L : ℕ} (hc : c.OpsLe K)
    (hf : ∀ a ∈ c.value.support, (f a).OpsLe L) : (c.bind f).OpsLe (K+L) := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  exact Nat.add_le_add (hc x hx) (hf x.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨x,hx,rfl⟩) y hy)

@[simp] theorem dist_pay_pure (k : ℕ) (a : α) : (pay k (pure a)).dist = PMF.pure (a,k) := by
  simp [pay, tick, bind, pure, PMF.pure_map]
theorem opsLe_pay_pure (k : ℕ) (a : α) : (pay k (pure a)).OpsLe k := by
  simp [OpsLe, pay, tick, bind, pure]

@[simp] theorem pay_pure_bind (k : ℕ) (a : α) (f : α → Comp β) :
    (pay k (pure a)).bind f = pay k (f a) := by
  simp [pay,bind_assoc]

@[simp] theorem pay_pay (k j : ℕ) (c : Comp α) : pay k (pay j c) = pay (k+j) c := by
  simp [pay, tick, bind, PMF.pure_bind, PMF.map_comp, Function.comp_def, Nat.add_assoc]

/-- Fix a supported intermediate value and final value. The largest first count
on that fibre leaves enough of the final budget for every second count. -/
theorem bind_output_costs (c : Comp α) (f : α → Comp β) {a : α} {b : β} {K : ℕ}
    (ha : a ∈ c.value.support) (hb : b ∈ (f a).value.support)
    (bound : ∀ k, (b,k) ∈ (c.bind f).dist.support → k ≤ K) :
    ∃ i j, (∀ k, (a,k) ∈ c.dist.support → k ≤ i) ∧
      (∀ k, (b,k) ∈ (f a).dist.support → k ≤ j) ∧ i+j ≤ K := by
  classical
  obtain ⟨⟨u,i₀⟩,hi₀,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  obtain ⟨⟨v,j₀⟩,hj₀,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  have pair i j (hi : (u,i) ∈ c.dist.support) (hj : (v,j) ∈ (f u).dist.support) : i+j ≤ K :=
    bound (i+j) ((PMF.mem_support_bind_iff _ _ _).mpr
      ⟨(u,i), hi, (PMF.mem_support_map_iff _ _ _).mpr ⟨(v,j), hj, rfl⟩⟩)
  let pred := fun i => (u,i) ∈ c.dist.support
  let i := Nat.findGreatest pred K
  have bounded k (hk : pred k) : k ≤ K := by have := pair k j₀ hk hj₀; omega
  have largest : pred i := Nat.findGreatest_spec (bounded i₀ hi₀) hi₀
  refine ⟨i, K-i, fun k hk => Nat.le_findGreatest (bounded k hk) hk, ?_, by
    have := bounded i largest; omega⟩
  intro j hj
  have := pair i j largest hj
  omega

theorem failure_bind (c : Comp α) (f : α → Comp β) (bad : Set α) (fail : Set β)
    (ε δ : ENNReal) (hc : FasterSVP.RAM.prob c.value bad ≤ ε)
    (hf : ∀ a ∈ c.value.support, a ∉ bad → FasterSVP.RAM.prob (f a).value fail ≤ δ) :
    FasterSVP.RAM.prob (c.bind f).value fail ≤ ε + δ := by
  classical
  rw [value_bind c f, FasterSVP.RAM.prob, PMF.toOuterMeasure_bind_apply]
  change (∑' a, c.value a * ((f a).value).toOuterMeasure fail) ≤ ε + δ
  calc
    (∑' a, c.value a * ((f a).value).toOuterMeasure fail)
        ≤ ∑' a, c.value a * ((if a ∈ bad then 1 else 0) + δ) := by
      apply ENNReal.tsum_le_tsum
      intro a
      by_cases ha : a ∈ c.value.support
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hbad : a ∈ bad
        · rw [ite_eq_left hbad]
          have hprob : ((f a).value).toOuterMeasure fail ≤ 1 := by
            calc
              _ ≤ ((f a).value).toOuterMeasure Set.univ :=
                ((f a).value).toOuterMeasure.mono (Set.subset_univ _)
              _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff (f a).value Set.univ).mpr
                (Set.subset_univ _)
          exact hprob.trans (by simp)
        · have hδ : ((f a).value).toOuterMeasure fail ≤ δ := by
            simpa [FasterSVP.RAM.prob] using hf a ha hbad
          rw [ite_eq_right hbad]
          simpa using hδ
      · have ha0 : c.value a = 0 := by simpa [PMF.mem_support_iff] using ha
        simp [ha0]
    _ = c.value.toOuterMeasure bad + δ := by
      simp_rw [mul_add]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, c.value.tsum_coe, one_mul,
        PMF.toOuterMeasure_apply]
      congr 1
      apply tsum_congr
      intro a
      by_cases h : a ∈ bad <;> simp [h]
    _ ≤ ε + δ := by
      have hc' : c.value.toOuterMeasure bad ≤ ε := by
        simpa [FasterSVP.RAM.prob] using hc
      exact add_le_add_left hc' δ

end Comp
end LinftySVP.Layered
