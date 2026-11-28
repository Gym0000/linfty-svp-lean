import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryChain

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- Operational correctness on arbitrary completions when a numerical subcall
initially supplies its execution budget after seeing the physical input. -/
def PhysicalRule (t : Text) (D : Finset ℕ) (P Q : Memory → Prop) :=
  ∀ u, P u → ∃ v, MV.Physical t u v ∧ SameOutside D u v ∧ Q v

namespace PhysicalRule

theorem uniform {t D P Q} (f : SlideSteps.Fragment t D P Q) : PhysicalRule t D P Q := by
  obtain ⟨b,go⟩ := f
  intro u h
  exact MV.Physical.exists_result b (P := fun v => SameOutside D u v ∧ Q v) (fun w fit => go w fit u h)

end PhysicalRule
end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
