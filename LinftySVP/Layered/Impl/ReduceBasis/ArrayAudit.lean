import LinftySVP.Layered.Impl.ReduceBasis.ArrayInstructions
import Std.Data.TreeMap.Lemmas

/-! Executable per-input resource verification for the deterministic array
kernels. Only known words can be read. A successful audit gives exact runs in
every placement and for every concrete completion of the initial word map. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayAudit
open Algorithm Structured Kit ArrayKernel

abbrev Words := Std.TreeMap ℕ ℤ
def facts (s : Words) : Store := fun i => s[i]?

theorem facts_insert (s : Words) (i : ℕ) (z : ℤ) : facts (s.insert i z)=Put (facts s) i z := by
  funext j
  by_cases e : j=i
  · subst j; simp [facts,Put]
  · simp [facts,Put,e,Std.TreeMap.getElem?_insert,show compare i j≠.eq from by simpa using Ne.symm e]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayAudit
