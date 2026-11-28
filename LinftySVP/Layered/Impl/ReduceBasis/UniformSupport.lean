import LinftySVP.Layered.Impl.ReduceBasis.SlideChargeMeter
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterLoop

/-! Completion-independent budgets for finitely many possible borrowed
addresses. The maxima below choose alternatives, so they do not charge all
alternatives as if they had actually executed. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformSupport
open Algorithm Structured Kit ArrayKernel SlideSteps

theorem alternatives {t : Text} {D : Finset ℕ} {P Q R : Memory → Prop}
    (left : Fragment t D P R) (right : Fragment t D Q R) :
    Fragment t D (fun u => P u ∨ Q u) R := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨b,hb⟩ := right
  refine ⟨⟨max a.steps b.steps,max a.top b.top,max a.width b.width⟩,fun w fit u h => ?_⟩
  rcases h with h|h
  · obtain ⟨v,k,st,le,fr,out⟩ := ha w ⟨(le_max_left ..).trans fit.1,(le_max_left ..).trans fit.2⟩ u h
    exact ⟨v,k,st,le.trans (le_max_left ..),fr,out⟩
  · obtain ⟨v,k,st,le,fr,out⟩ := hb w ⟨(le_max_right ..).trans fit.1,(le_max_right ..).trans fit.2⟩ u h
    exact ⟨v,k,st,le.trans (le_max_right ..),fr,out⟩

/-- The bound is chosen before the completion, including when that completion
chooses which address in the finite set contains the borrowed result. -/
theorem finite {ι : Type*} (choices : Finset ι) {t : Text} {D : Finset ℕ}
    {P : ι → Memory → Prop} {Q : Memory → Prop}
    (each : ∀ i ∈ choices, Fragment t D (P i) Q) :
    Fragment t D (fun u => ∃ i ∈ choices, P i u) Q := by
  classical
  induction choices using Finset.induction_on with
  | empty => exact ⟨⟨0,0,0⟩,fun _ _ _ h => False.elim (by simpa using h)⟩
  | @insert i s fresh ih =>
    have rest := ih (fun j hj => each j (Finset.mem_insert_of_mem hj))
    exact (alternatives (each i (Finset.mem_insert_self ..)) rest).weaken (by
      rintro u ⟨j,hj,h⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact Or.inl h
      · exact Or.inr ⟨j,hj,h⟩) (fun _ => id)

theorem boundedPointer (limit : ℕ) {t : Text} {D : Finset ℕ}
    {P : ℕ → Memory → Prop} {Q : Memory → Prop}
    (each : ∀ p < limit, Fragment t D (P p) Q) :
    Fragment t D (fun u => ∃ p < limit, P p u) Q := by
  simpa only [Finset.mem_range] using finite (Finset.range limit) (fun p hp => each p (Finset.mem_range.mp hp))

/-- Reuse the measured counted loop with an arbitrary uniform fragment for
each mathematical index. The finite maximum is chosen before memory. -/
theorem times (i k len : MV.R) (body : Text) (n : ℕ) (I : ℕ → Memory → Prop) (W : Finset ℕ)
    (ik : i.val ≠ k.val) (il : i.val ≠ len.val) (hi : 46 < i.val) (hk : 46 < k.val)
    (fi : i.val∉W) (fk : k.val∉W) (fo : 45∉W)
    (stable : ∀ j {a b}, SameOutside (MV.cursors i k) a b → I j a → I j b)
    (step : ∀ j : Fin n, Fragment body W
      (fun u => I j.val u ∧ u i.val=(j.val : ℤ) ∧ u k.val=((n-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1))) :
    Fragment (MV.times i k len body) (MV.cursors i k ∪ W)
      (fun u => I 0 u ∧ u len.val=(n : ℤ) ∧ u 44=0 ∧ u 45=1) (I n) := by
  classical
  let b (j : Fin n) := Classical.choose (step j)
  let fee := Finset.univ.sup (fun j => (b j).steps)
  apply SlideMemory.uniformPaid
  apply SlideMeasure.timesPaid i k len body n fee I W ik il hi hk fi fk fo stable
  intro j
  refine ⟨b j,fun w fit u hu => ?_⟩
  obtain ⟨v,l,st,bd,fr,out⟩ := Classical.choose_spec (step j) w fit u hu
  exact ⟨v,l,st,bd.trans (Finset.le_sup (f := fun j => (b j).steps) (Finset.mem_univ j)),fr,out⟩

/-- Preserve the old functional/frame proof and prove only equality of the
actual read budgets. No bound is selected after seeing the completion. -/
theorem block (os : Ops) {D : Finset ℕ} {P Q : Memory → Prop}
    (det : ∀ o∈os, ∀ r, o.lower bank 0≠.fairBit r)
    (agree : ∀ u v, P u → P v → blockBudget os u=blockBudget os v)
    (spec : SlideMemory.PhysicalRule (Layered.block os) D P Q) :
    Fragment (Layered.block os) D P Q := by
  apply Fragment.uniformBlock os D P Q det agree
  intro u hu
  obtain ⟨v,phys,fr,out⟩ := spec u hu
  let b := blockBudget os u
  exact phys.memory (Steps.block os (safeOfFit os u det b.window b.fits_window)) ▸ And.intro fr out

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformSupport
