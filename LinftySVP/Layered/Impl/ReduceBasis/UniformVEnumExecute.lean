import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumSlots

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- Physical resource part of a fragment. The enclosing deterministic rule
recovers the actual exit, its cost ledger and its frame. -/
def Runs (t : Text) (P : Memory → Prop) : Prop :=
  ∃ B : Budget, ∀ w, B.fits w → ∀ a, P a → ∃ b k, Steps w t a b k ∧ k≤B.steps

theorem Runs.family {t P}
    (f : ∀ (a : {u : Memory // P u} → Memory), (∀ j, P (a j)) → ∃ b, Path t a b) : Runs t P := by
  obtain ⟨b,B,h⟩ := f Subtype.val Subtype.property
  refine ⟨B,fun w fit u hu => ?_⟩
  obtain ⟨k,s,l⟩ := h w fit ⟨u,hu⟩
  exact ⟨_,_,s,l⟩

theorem Runs.use {ι : Type*} {t P} (f : Runs t P) (a : ι → Memory) (h : ∀ j, P (a j)) :
    ∃ b, Path t a b := by
  obtain ⟨B,run⟩ := f
  choose b k st bd using fun j => run B.window B.fits_window (a j) (h j)
  refine ⟨b,B,fun w fit j => ?_⟩
  obtain ⟨v,n,p,l⟩ := run w fit _ (h j)
  exact ⟨n,uniqueMemory p (st j) ▸ p,l⟩

theorem Runs.fromFragment {t D P Q} (f : Fragment t D P Q) : Runs t P :=
  Runs.family (fun a h => by obtain ⟨b,p,_,_⟩ := Path.run f a h; exact ⟨b,p⟩)

theorem Runs.withSpec {t D P Q} (f : Runs t P) (spec : SlideMemory.PhysicalRule t D P Q) : Fragment t D P Q :=
  Path.fragment spec f.use

theorem Runs.weaken {t P Q} (f : Runs t P) (h : ∀ u, Q u → P u) : Runs t Q := by
  obtain ⟨B,go⟩ := f
  exact ⟨B,fun w hw a hh => go w hw a (h a hh)⟩

theorem Runs.bounded {t : Text} {P : ℕ → Memory → Prop} (limit : ℕ) (f : ∀ i<limit, Runs t (P i)) :
    Runs t (fun a => ∃ i<limit, P i a) := by
  classical
  choose B go using fun i : Fin limit => f i i.isLt
  let all := Finset.univ (α := Fin limit)
  refine ⟨⟨all.sup (fun i => (B i).steps),all.sup (fun i => (B i).top),all.sup (fun i => (B i).width)⟩,?_⟩
  rintro w fit a ⟨i,hi,h⟩
  let j : Fin limit := ⟨i,hi⟩
  have le (f : Fin limit → ℕ) : f j≤all.sup f := Finset.le_sup (Finset.mem_univ j)
  obtain ⟨v,k,st,bd⟩ := go j w ⟨(le (fun i => (B i).top)).trans fit.1,(le (fun i => (B i).width)).trans fit.2⟩ a h
  exact ⟨v,k,st,bd.trans (le (fun i => (B i).steps))⟩

theorem borrowed {d n vp : ℕ} {a : Memory} {v : ℚ × Coeff d}
    (sel : Face.Selected v a) (bor : Face.Borrow vp d n a) :
    ∃ sp<vp+n*d+1, a Face.winner.val=(sp : ℤ) ∧ CoeffAt a sp v.2 := by
  obtain ⟨sp,ptr,vec⟩ := sel.vector
  refine ⟨sp,?_,ptr,vec⟩
  rcases bor with no|⟨i,x⟩
  · change a 134=0 at no; omega
  · change a 134=_ at x
    have le := Nat.mul_le_mul_right d i.isLt.le
    omega

/-- A model-indexed while. The next state is selected before the completion,
and the guard strictly decreases, including transitions directly to zero. -/
theorem whileRuns {S : Type*} (r : R) (body : Text) (D : Finset ℕ) (P : S → Memory → Prop)
    (guard : S → ℕ) (next : S → S) (hc : ctl∈D)
    (word : ∀ s a, P s a → a r.val=(guard s : ℤ))
    (reset : ∀ s a, P s a → P s (a.update ctl 1))
    (decreases : ∀ s, 0<guard s → guard (next s)<guard s)
    (step : ∀ s, 0<guard s → Fragment body D (P s) (P (next s))) (s : S) :
    Fragment (.whilePos r body) D (P s) (fun _ => True) := by
  induction s using (measure guard).wf.induction with
  | h s ih =>
    by_cases on : 0<guard s
    · exact Fragment.more (x := (guard s : ℤ)) (by exact_mod_cast on) (word s) hc (reset (next s))
        (step s on) (ih (next s) (decreases s on))
    · exact Fragment.done (x := (guard s : ℤ)) (by exact_mod_cast on) (word s) hc (fun _ _ => trivial)

theorem moveU (dst src : R) (z : ℤ) :
    Fragment (op (mov dst src)) {dst.val} (fun a => a src.val=z ∧ a 44=0) (fun b => b dst.val=z) := by
  apply SlideSwitch.atom (det := by simp [mov,Named.Op.lower])
  · intro u v h g
    simp [mov,zero,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,g.1,h.2,g.2]
  · intro u h
    simp [mov,zero,Named.Op.lower,bank,Op.eval,h.1,h.2]
    exact (SameOutside.refl _ _).update (by simp) _

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
