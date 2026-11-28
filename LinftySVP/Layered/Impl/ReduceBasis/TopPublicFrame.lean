import LinftySVP.Layered.Impl.ReduceBasis.TopUniformRow
import LinftySVP.Algorithm.LeafR03PhysicalVisitPrefixCore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open Algorithm.LeafComplete.R03.PhysicalVisitPrefix (WritePrefix writeTarget)

/-- A placed interval with a public prefix cannot write any address at
or above hi. This includes transient random and indirect store writes. -/
theorem aboveHigh {w t u v k} (path : Steps w t u v k) : SameOutside (Finset.range w.hi) u v := by
  let s : State := ⟨0,u,false,0,0⟩
  let prog := fragment ctl (lowered t) 0
  obtain ⟨z,mem,_,_,go⟩ := path s rfl
  have span := go prog rfl (At.self prog) (lowered t).size (by simp [s])
  have writes : WritePrefix prog s k (Finset.range w.hi) := by
    intro j hj q hq live op fetch i dest
    have bound := span.prefix j hj q hq live op fetch
    cases op <;> simp [writeTarget] at dest <;> subst i <;>
      simp only [Finset.mem_range] <;> simp only [WordRAM.Compiler.InstructionBounds] at bound <;> tauto
  exact mem ▸ writes.frame k le_rfl z (by rw [span.run]; simp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
