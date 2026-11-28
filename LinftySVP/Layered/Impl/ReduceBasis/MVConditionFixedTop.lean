import LinftySVP.Layered.Impl.ReduceBasis.MVMappedModel
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameInputs
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCode
import LinftySVP.Layered.Impl.ReduceBasis.MVRegisterRestore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Condition
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

private theorem prefix_le {P : Program} {k n : ℕ} {s z a : State}
    (whole : run P k s=PMF.pure z) (early : run P n s=PMF.pure a)
    (endPc : P.length=z.pc) (alive : z.halted=false) (live : a.halted=false) : n≤k := by
  by_contra! late
  have outOfRange : P[z.pc]?=none := List.getElem?_eq_none_iff.mpr endPc.le
  have dead : (step P z)=PMF.pure {z with halted:=true} := by
    simp [step,FasterSVP.RAM.step,alive,outOfRange]
  have hn : n=k+(n-k-1+1) := by omega
  rw [hn,run_add,whole,PMF.pure_bind] at early
  change (step P z).bind (run P (n-k-1))=PMF.pure a at early
  rw [dead,PMF.pure_bind,run_halted _ _ _ rfl] at early
  have eq : a={z with halted:=true} := (PMF.mem_support_pure_iff _ _).mp (early.symm ▸ (by simp : a∈(PMF.pure a).support))
  rw [eq] at live; contradiction

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Condition
