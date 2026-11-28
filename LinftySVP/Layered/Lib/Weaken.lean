import LinftySVP.Layered.Lib.Refine

/-! Monotone changes of contract price, prefix envelope and output-conditioned counts. -/
noncomputable section
namespace LinftySVP.Layered.Refines
open Algorithm Structured Constructors.Resources
variable {α β : Type*} {ctl U V L : ℕ} {t : Stmt} {entry : Memory → Prop}
  {c : Returning ctl t entry} {P : α → HProp} {Q : β → HProp} {decode : Memory → β}
  {f g : α → Comp β} {e d : Envelope}

theorem unit_mono (h : Refines c P Q decode f U L e) (le : U ≤ V) :
    Refines c P Q decode f V L e :=
  { h with
    time := fun x s F hs live place z hz K hk =>
      (h.time x s F hs live place z hz K hk).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right K le) _) }

theorem env_mono (h : Refines c P Q decode f U L e)
    (hc : e.cells ≤ d.cells) (hw : e.width ≤ d.width) :
    Refines c P Q decode f U L d :=
  { h with
    «prefix» := fun x prog s F hs live place hl cells width h₁ h₂ =>
      h.prefix x prog s F hs live place hl cells width (hc.trans h₁) (hw.trans h₂) }

/-- For each supported old count there is a supported larger count for the
same output. The time field is quantified over upper bounds of that fibre. -/
theorem model_mono (h : Refines c P Q decode f U L e)
    (law : ∀ x, (f x).value = (g x).value)
    (larger : ∀ x y k, (y,k) ∈ (f x).dist.support →
      ∃ j, (y,j) ∈ (g x).dist.support ∧ k ≤ j) :
    Refines c P Q decode g U L e :=
  { h with
    distribution := fun x s F hs => (h.distribution x s F hs).trans (law x)
    time := fun x s F hs live place z hz K hk =>
      h.time x s F hs live place z hz K fun k hmem => by
        obtain ⟨j,hj,hle⟩ := larger x _ k hmem
        exact hle.trans (hk j hj) }

end LinftySVP.Layered.Refines
