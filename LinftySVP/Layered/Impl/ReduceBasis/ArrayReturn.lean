import LinftySVP.Layered.Impl.ReduceBasis.ArrayContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Model Kit

abbrev Invocation {K} (l : Layout K) (t : Text) (h h' : Headers) (a b : Grid K) :=
  ∀ bg, Nonempty (Path t ((l.withBG bg).store h a) ((l.withBG bg).store h' b))

theorem returnFrame {K D t h h' a b} (l : Layout K) (cover : Covers D l)
    (family : Invocation l t h h' a b) (w : Window) (m : Memory)
    (fit : (Classical.choice (family (fun _ => none))).budget.fits w)
    (input : Represents ((l.withBG (fun _ => none)).store h a) m) :
    ∃ v k, Steps w t m v k ∧ k≤(Classical.choice (family (fun _ => none))).budget.steps ∧
      SameOutside D m v ∧ Represents ((l.withBG (fun _ => none)).store h' b) v := by
  obtain ⟨v,k,path,fee,_,rep⟩ := (Classical.choice (family (fun _ => none))).run w m fit input
  let f := Classical.choice (family (fun i => some (m i)))
  obtain ⟨v',_,path',_,_,rep'⟩ := f.run f.budget.window m f.budget.fits_window (background_entry l h a m input)
  refine ⟨v,k,path,fee,?_,rep⟩
  intro i hi; rw [uniqueMemory path path']; apply rep'
  let ext := l.withBG (fun i => some (m i))
  have no : ¬ ∃ g, ext.physical g=i := by rintro ⟨g,rfl⟩; exact hi (cover.field g)
  change ext.store h' b i=some (m i)
  simp only [Layout.store,dite_eq_right no,finish,if_neg (fun hit => hi (cover.scratch hit))]; rfl

variable {K : Type} {D : Finset ℕ} {l : Layout K} {t : Text} {h h' : Headers} {a b : Grid K}

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
